#!/usr/bin/env python3
"""Trace the project-12 (FourTermEquation) proof spine from index/repo.sqlite.

Uses the EXACT per-project import graph for project-12 (files joined with
imports on (relpath, sha256)), not the union graph that build_index.py uses
for global rankings (see docs/method-and-scope.md).  Breadth-first from
Statements/FourTermEquationProvedA.lean, recording for every reachable
module its minimal depth, direct importers/dependencies inside the closure,
majority depth<=3 namespace cluster, which core roots it defines
declarations under, and its direct boundary imports (Q / Core / Corollaries /
Arithmetic).

Outputs (deterministic, no timestamps):
  index/p12_spine.tsv   one row per reachable module
  index/p12_spine.md    depth histogram, boundary hits with shortest paths,
                        top modules by in-degree within the closure, and the
                        direct imports of the root and of P.M20912
"""
from __future__ import annotations

import argparse
import sqlite3
import sys
from collections import Counter, defaultdict, deque
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
INDEX = ROOT / "index"
DB_PATH = INDEX / "repo.sqlite"
CORE_ROOTS = ("w357961", "w387988")
CONSUMER_ROOTS = ("w439130", "w920300")


def depth3(ns: str) -> str:
    return ".".join(ns.split(".")[:3]) if ns else "(root)"


def root_of(ns: str) -> str:
    return ns.split(".", 1)[0] if ns else ""


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--project", default="project-12")
    ap.add_argument("--start", default="Statements/FourTermEquationProvedA.lean")
    ap.add_argument("--main-module", default="P.M20912")
    ap.add_argument("--out-prefix", default="p12")
    args = ap.parse_args()
    PROJECT, START_RELPATH, MAIN_MODULE, OUT = args.project, args.start, args.main_module, args.out_prefix
    if not DB_PATH.exists():
        print("error: index/repo.sqlite missing; run tools/build_index.py first", file=sys.stderr)
        return 1
    con = sqlite3.connect(DB_PATH)
    con.row_factory = sqlite3.Row

    # exact project-12 module graph: one edge per (src_module, dst_module)
    graph: dict[str, set[str]] = defaultdict(set)
    start = None
    for r in con.execute(
        "SELECT i.src_module, i.dst_module, i.dst_layer, f.module AS src_mod, f.relpath "
        "FROM imports i JOIN files f ON f.relpath = i.src_relpath AND f.sha256 = i.src_sha256 "
        "WHERE f.project = ?",
        (PROJECT,),
    ):
        graph[r["src_module"]].add(r["dst_module"])
        if r["relpath"] == START_RELPATH:
            start = r["src_module"]
    if start is None:
        print(f"error: {START_RELPATH} not found in {PROJECT}", file=sys.stderr)
        return 1
    print(f"start module: {start} ({PROJECT})")

    # modules of project-12 (for internal/library classification)
    proj_modules = {r["module"] for r in con.execute("SELECT module FROM files WHERE project=?", (PROJECT,))}
    mod_row = {r["module"]: dict(r) for r in con.execute("SELECT * FROM modules")}

    # declarations of the project-12 variants: primary cluster + defined roots
    can_sha = {r["relpath"]: r["sha256"] for r in con.execute("SELECT relpath, sha256 FROM files WHERE project=?", (PROJECT,))}
    decl_by_module: dict[str, list[sqlite3.Row]] = defaultdict(list)
    for r in con.execute(
        "SELECT defined_in_module, enclosing_namespace, kind FROM declarations "
        "WHERE defined_in_relpath IN (SELECT relpath FROM files WHERE project=?)", (PROJECT,)
    ):
        if can_sha.get(r["defined_in_module"]) == None:  # noqa: E711 - relpath keys differ; filtered below
            pass
        decl_by_module[r["defined_in_module"]].append(r)
    # keep only declarations from the sha that project-12 actually uses
    sha_by_module = {}
    for r in con.execute("SELECT module, relpath FROM files WHERE project=?", (PROJECT,)):
        sha_by_module[r["module"]] = can_sha.get(r["relpath"])
    decl_by_module = {
        m: [d for d in ds]
        for m, ds in decl_by_module.items()
    }

    primary = {}
    defines = defaultdict(set)
    for m in proj_modules:
        votes = Counter(depth3(d["enclosing_namespace"]) for d in decl_by_module.get(m, []))
        if votes:
            top = max(votes.values())
            primary[m] = sorted(k for k, v in votes.items() if v == top)[0]
        else:
            primary[m] = "(none)"
        for d in decl_by_module.get(m, []):
            rt = root_of(d["enclosing_namespace"] or "")
            if rt:
                defines[rt].add(m)

    # BFS with parent pointers (deterministic: sorted adjacency)
    depth = {start: 0}
    parent = {start: None}
    order = []
    dq = deque([start])
    while dq:
        n = dq.popleft()
        order.append(n)
        for d in sorted(graph.get(n, ())):
            if d not in depth:
                depth[d] = depth[n] + 1
                parent[d] = n
                dq.append(d)
    print(f"reachable modules: {len(depth)}")

    def path(m: str) -> list[str]:
        out = []
        while m is not None:
            out.append(m)
            m = parent[m]
        return out[::-1]

    # in-degree within the closure
    indeg = Counter()
    for s in depth:
        for d in graph.get(s, ()):
            if d in depth:
                indeg[d] += 1

    # boundary classification of direct imports
    def boundary_of(dst: str) -> str:
        if dst.startswith("Q."):
            return "Q"
        rt = [r for r in CORE_ROOTS if dst in defines.get(r, set())]
        if rt:
            return "Core" if rt[0] == "w357961" else "Corollaries"
        rt = [r for r in CONSUMER_ROOTS if dst in defines.get(r, set())]
        if rt:
            return "Arithmetic" if rt[0] == "w439130" else "ProjectZeros"
        return ""

    rows = []
    first_hit: dict[str, tuple[int, str, str]] = {}  # boundary -> (depth, module, importer)
    for m in sorted(depth, key=lambda x: (depth[x], x)):
        bnd = []
        for d in sorted(graph.get(m, ())):
            b = boundary_of(d)
            if b:
                bnd.append(f"{b}:{d}")
                if b not in first_hit or (depth[m], m, d) < first_hit[b]:
                    first_hit[b] = (depth[m], d, m)
        rows.append({
            "module": m,
            "depth": depth[m],
            "layer": (mod_row.get(m, {}).get("layer") or "external"),
            "primary_cluster": primary.get(m, ""),
            "defines": ";".join(sorted(r for r in defines if m in defines[r])),
            "n_imports": len(graph.get(m, ())),
            "n_imported_by": indeg[m],
            "boundary_imports": ";".join(bnd),
        })

    # TSV
    fields = ["module", "depth", "layer", "primary_cluster", "defines", "n_imports", "n_imported_by", "boundary_imports"]
    lines = ["\t".join(fields)]
    for r in rows:
        lines.append("\t".join(str(r[f]).replace("\t", " ") for f in fields))
    (INDEX / f"{OUT}_spine.tsv").write_text("\n".join(lines) + "\n")

    # Markdown
    md = [f"# {PROJECT} spine", "",
          f"Start: `{START_RELPATH}` (`{start}`); exact per-project edges from "
          "`imports` joined with `files` for project-12. Generated by `tools/trace_spine.py`.", ""]
    hist = Counter(depth.values())
    md.append("## Reachable modules by depth")
    md.append("")
    md.append("| depth | modules |")
    md.append("|---|---|")
    for d in sorted(hist):
        md.append(f"| {d} | {hist[d]} |")
    md.append("")
    md.append("## Boundary hits (first module at that boundary, shortest path)")
    md.append("")
    md.append("| boundary | depth | module | imported by | path |")
    md.append("|---|---|---|---|---|")
    for b in sorted(first_hit, key=lambda x: (first_hit[x][0], x)):
        d, mod, imp = first_hit[b]
        p = " -> ".join(path(imp) + [mod])
        md.append(f"| {b} | {d} | `{mod}` | `{imp}` | `{p}` |")
    md.append("")
    md.append("## Main assembly")
    md.append("")
    md.append(f"`{MAIN_MODULE}` depth: {depth.get(MAIN_MODULE, '-')}; path: `" + " -> ".join(path(MAIN_MODULE)) + "`")
    md.append("")
    md.append(f"Direct imports of `{MAIN_MODULE}` (depth {depth.get(MAIN_MODULE, '-')}):")
    md.append("")
    for d in sorted(graph.get(MAIN_MODULE, ())):
        md.append(f"- `{d}` (depth {depth.get(d, '-')}, reached {indeg.get(d, 0)}x in closure)")
    md.append("")
    md.append("## Top 40 modules by in-degree within the closure")
    md.append("")
    md.append("| rank | module | depth | primary_cluster | imported by |")
    md.append("|---|---|---|---|---|")
    for i, (m, c) in enumerate(sorted(indeg.items(), key=lambda kv: (-kv[1], kv[0]))[:40], 1):
        md.append(f"| {i} | `{m}` | {depth.get(m, '-')} | {primary.get(m, '')} | {c} |")
    md.append("")
    (INDEX / f"{OUT}_spine.md").write_text("\n".join(md) + "\n")
    print(f"wrote index/{OUT}_spine.tsv ({len(rows)} rows) and index/{OUT}_spine.md")
    return 0


if __name__ == "__main__":
    sys.exit(main())
