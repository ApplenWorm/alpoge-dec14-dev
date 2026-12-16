#!/usr/bin/env python3
"""Dump Phase-3 core structure for w357961 and w387988 from index/repo.sqlite.

Read-only with respect to Arithmetic/ and to maps/.  Definitions (all
deterministic; no timestamps in outputs):

* A module *defines* root R if some declaration (any variant) has
  enclosing_namespace == R or under R.  This reproduces the 2,268 /
  3,215 module counts in index/top_modules.md.
* A module's *primary cluster* (depth <= 3) is the majorityvote, over its
  canonical-variant declarations, of the depth<=3 prefix of the enclosing
  namespace (root-only declarations vote for the root itself; ties broken
  lexicographically).  Modules with no canonical declarations are "(none)".
  Q modules use the same rule on their (obfuscated) Q namespaces.
* The union module graph has one edge src->dst per distinct
  (src_module, dst_module) import pair over all variants with an internal
  dst.  In-degree = number of distinct src modules.
* Sub-namespace edges aggregate that graph by primary depth<=3 cluster of
  src and dst, keeping only edges touching a w357961/w387988 cluster.
* Hubs: top 100 modules defining each root, by (indegree, variant-import
  rows, module).
* Boundary: dst modules defining a core root, ranked by the number of
  distinct primary-w439130 (resp. primary-w920300) src modules importing
  them.  Primary (not defining-any) consumers avoid double counting the
  (near-empty) mixed-module overlap.
* Declaration extracts use the canonical variant (modules.canonical_sha),
  deduplicated by full_name < relpath, first by line.
* Q usage per selected module: direct Q imports (union graph), transitive
  Q-module count (BFS on the union graph), and obfuscated leaves occurring
  in its canonical signatures that maps/symbols.json already names from Q.

Outputs in index/: core_dump.md, core_subnamespaces.tsv, core_edges.tsv,
core_hubs.tsv, core_boundary.tsv, core_declarations.tsv,
core_exported_signatures.tsv, core_q_usage.tsv.
"""
from __future__ import annotations

import json
import re
import sqlite3
import sys
from collections import Counter, defaultdict, deque
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
INDEX = ROOT / "index"
MAPS = ROOT / "maps"
DB_PATH = INDEX / "repo.sqlite"
CORE_ROOTS = ("w357961", "w387988")
CONSUMER_ROOTS = ("w439130", "w920300")
OBF_RE = re.compile(r"\b[vw]\d{6}\b")
Q_NS_PREFIXES = ("w552359", "w548559", "v921748", "w933934", "w451774", "w983227", "Comp", "W")


def depth3(ns: str) -> str:
    if not ns:
        return "(root)"
    parts = ns.split(".")
    return ".".join(parts[:3])


def root_of(cluster: str) -> str:
    return cluster.split(".")[0]


def main() -> int:
    if not DB_PATH.exists():
        print("error: index/repo.sqlite missing; run tools/build_index.py first", file=sys.stderr)
        return 1
    con = sqlite3.connect(DB_PATH)
    con.row_factory = sqlite3.Row

    modules = {}  # module -> row dict
    for r in con.execute("SELECT module, relpath, layer, n_variants, project_mask, canonical_sha, topo_layer FROM modules"):
        modules[r["module"]] = dict(r)
    modset = set(modules)

    # canonical declarations per module (sha == modules.canonical_sha)
    sha_of = {m: mm["canonical_sha"] for m, mm in modules.items()}
    can_decls = defaultdict(list)
    for r in con.execute(
        "SELECT d.full_name, d.decl_name, d.base_name, d.kind, d.enclosing_namespace, "
        "d.defined_in_relpath, d.defined_in_module, d.line_no, d.signature, d.defined_in_sha256 "
        "FROM declarations d"
    ):
        if sha_of.get(r["defined_in_module"]) == r["defined_in_sha256"]:
            can_decls[r["defined_in_module"]].append({k: r[k] for k in r.keys() if k != "defined_in_sha256"})
    for m in can_decls:
        can_decls[m].sort(key=lambda d: (d["defined_in_relpath"], d["line_no"], d["full_name"]))

    # representative project per (relpath, canonical sha)
    rep_project = {}
    for relpath, sha, project in con.execute("SELECT relpath, sha256, project FROM files ORDER BY project"):
        rep_project.setdefault((relpath, sha), project)

    # primary cluster per module (majority vote, lexicographic tie-break)
    primary = {}
    for m, mm in modules.items():
        votes = Counter(depth3(d["enclosing_namespace"]) for d in can_decls.get(m, []))
        if votes:
            top = max(votes.values())
            primary[m] = sorted(k for k, v in votes.items() if v == top)[0]
        else:
            primary[m] = "(none)"

    # defining sets (any variant) per root
    defining = {}
    for root in CORE_ROOTS + CONSUMER_ROOTS:
        defining[root] = {
            r[0] for r in con.execute(
                "SELECT DISTINCT defined_in_module FROM declarations "
                "WHERE enclosing_namespace=? OR enclosing_namespace LIKE ?",
                (root, root + ".%"),
            )
        }

    # union graph + indegrees
    edges = set()
    indeg_variant = Counter()
    for src, dst in con.execute("SELECT src_module, dst_module FROM imports"):
        indeg_variant[dst] += 1
        if dst in modset:
            edges.add((src, dst))
    indeg = Counter(d for _, d in edges)
    graph = defaultdict(set)
    for s, d in edges:
        graph[s].add(d)

    # ---- subnamespaces depth<=3 (canonical decls, dedup by full+relpath) ----
    ns_rows = []
    ns_decl_kinds = defaultdict(Counter)
    seen_decl = set()
    for m in sorted(can_decls):
        for d in can_decls[m]:
            key = (d["full_name"], d["defined_in_relpath"])
            if key in seen_decl:
                continue
            seen_decl.add(key)
            enc = d["enclosing_namespace"]
            if not (enc == "" or any(enc == r or enc.startswith(r + ".") for r in CORE_ROOTS)):
                continue
            for i in range(1, min(3, len(enc.split("."))) + 1) if enc else []:
                ns_decl_kinds[".".join(enc.split(".")[:i])][d["kind"]] += 1
    all_ns = set()
    for m, ds in can_decls.items():
        for d in ds:
            enc = d["enclosing_namespace"]
            if enc and any(enc == r or enc.startswith(r + ".") for r in CORE_ROOTS):
                parts = enc.split(".")
                for i in range(1, min(3, len(parts)) + 1):
                    all_ns.add(".".join(parts[:i]))
    # variant/instance/project counts from namespaces_summary (all variants)
    summary = {r["ns_path"]: dict(r) for r in con.execute("SELECT * FROM namespaces_summary")}
    for ns in sorted(all_ns):
        s = summary.get(ns, {})
        mods_primary = sum(1 for m in modules if primary.get(m) == ns)
        ns_rows.append({
            "ns_path": ns,
            "depth": ns.count(".") + 1,
            "root": root_of(ns),
            "canonical_decls": sum(ns_decl_kinds[ns].values()),
            "kinds": dict(sorted(ns_decl_kinds[ns].items())),
            "variants": s.get("variant_count", 0),
            "instances": s.get("instance_count", 0),
            "projects": bin(s.get("project_mask", 0)).count("1"),
            "modules_primary": mods_primary,
            "example_relpath": s.get("example_relpath", ""),
        })

    # ---- cluster edges (depth<=3), touching core ----
    cedge = Counter()
    for s, d in edges:
        sc, dc = primary.get(s, "(none)"), primary.get(d, "(none)")
        if root_of(sc) in CORE_ROOTS or root_of(dc) in CORE_ROOTS:
            cedge[(sc, dc)] += 1

    # ---- hubs (top 100 defining per root) ----
    hub_rows = []
    hubs_by_root = {}
    for root in CORE_ROOTS:
        ranked = sorted(defining[root], key=lambda m: (-indeg[m], -indeg_variant[m], m))[:100]
        hubs_by_root[root] = ranked
        for i, m in enumerate(ranked, 1):
            mm = modules[m]
            kinds = Counter(d["kind"] for d in can_decls.get(m, []))
            hub_rows.append({
                "root": root, "rank": i, "module": m, "relpath": mm["relpath"],
                "rep_project": rep_project.get((mm["relpath"], mm["canonical_sha"]), ""),
                "indegree": indeg[m], "indegree_variant_rows": indeg_variant[m],
                "topo_layer": mm["topo_layer"], "variants": mm["n_variants"],
                "projects": bin(mm["project_mask"]).count("1"),
                "primary_cluster": primary.get(m, "(none)"),
                "canonical_decls": sum(kinds.values()), "kinds": dict(sorted(kinds.items())),
            })

    # ---- boundary (primary-cluster consumers) ----
    boundary_rows = []
    boundary_by_pair = {}
    for consumer in CONSUMER_ROOTS:
        for root in CORE_ROOTS:
            cnt = Counter()
            for s, d in edges:
                if root_of(primary.get(s, "")) == consumer and d in defining[root]:
                    cnt[d] += 1
            ranked = [m for m, _ in sorted(cnt.items(), key=lambda kv: (-kv[1], -indeg[kv[0]], kv[0]))]
            boundary_by_pair[(consumer, root)] = ranked
            for i, m in enumerate(ranked[:100], 1):
                mm = modules[m]
                kinds = Counter(d["kind"] for d in can_decls.get(m, []))
                boundary_rows.append({
                    "consumer_root": consumer, "core_root": root, "rank": i, "module": m,
                    "relpath": mm["relpath"],
                    "rep_project": rep_project.get((mm["relpath"], mm["canonical_sha"]), ""),
                    "consumer_importers": cnt[m], "indegree": indeg[m],
                    "topo_layer": mm["topo_layer"], "projects": bin(mm["project_mask"]).count("1"),
                    "primary_cluster": primary.get(m, "(none)"),
                    "canonical_decls": sum(kinds.values()), "kinds": dict(sorted(kinds.items())),
                })

    # ---- declarations extract: class/inductive/structure/abbrev, canonical, distinct ----
    decl_rows = []
    seen = set()
    for root in CORE_ROOTS:
        for m in sorted(defining[root]):
            for d in can_decls.get(m, []):
                if d["kind"] not in ("class", "inductive", "structure", "abbrev"):
                    continue
                key = (d["full_name"], d["defined_in_relpath"])
                if key in seen:
                    continue
                seen.add(key)
                if root_of(d["enclosing_namespace"]) != root and not (
                    d["enclosing_namespace"] == root or d["enclosing_namespace"].startswith(root + ".")
                ):
                    continue
                mm = modules[m]
                decl_rows.append({
                    "root": root, "kind": d["kind"], "full_name": d["full_name"],
                    "decl_name": d["decl_name"], "base_name": d["base_name"],
                    "enclosing_namespace": d["enclosing_namespace"], "module": m,
                    "relpath": d["defined_in_relpath"],
                    "rep_project": rep_project.get((d["defined_in_relpath"], mm["canonical_sha"]), ""),
                    "line_no": d["line_no"], "signature": d["signature"],
                })
    decl_rows.sort(key=lambda r: (r["root"], r["kind"], r["full_name"], r["relpath"]))

    # ---- exported signatures: all decls in hubs + top-50 boundary per pair ----
    sig_modules = set()
    for v in hubs_by_root.values():
        sig_modules.update(v)
    for v in boundary_by_pair.values():
        sig_modules.update(v[:50])
    sig_rows = []
    for m in sorted(sig_modules):
        mm = modules[m]
        for d in can_decls.get(m, []):
            sig_rows.append({
                "module": m, "relpath": d["defined_in_relpath"],
                "rep_project": rep_project.get((d["defined_in_relpath"], mm["canonical_sha"]), ""),
                "primary_cluster": primary.get(m, "(none)"),
                "kind": d["kind"], "full_name": d["full_name"], "base_name": d["base_name"],
                "enclosing_namespace": d["enclosing_namespace"], "line_no": d["line_no"],
                "signature": d["signature"],
            })
    sig_rows.sort(key=lambda r: (r["module"], r["line_no"], r["full_name"]))

    # ---- Q usage ----
    q_modules = {m for m in modules if modules[m]["layer"] == "Q"}
    symbols = json.loads((MAPS / "symbols.json").read_text()) if (MAPS / "symbols.json").exists() else {}
    q_leaf_name = {}
    for leaf, e in symbols.items():
        nss = e.get("namespaces") or [e.get("namespace", "")]
        if any(ns and (ns == p or ns.startswith(p + ".")) for ns in nss for p in Q_NS_PREFIXES):
            q_leaf_name[leaf] = e.get("name")
    # also direct Q decl leaves from Q canonical decls named in q map via namespaces filter above is enough

    def transitive(start):
        seen_m = set()
        dq = deque(graph.get(start, ()))
        while dq:
            n = dq.popleft()
            if n in seen_m:
                continue
            seen_m.add(n)
            dq.extend(graph.get(n, ()))
        return seen_m

    q_rows = []
    for m in sorted(sig_modules):
        direct_q = sorted(d for d in graph.get(m, ()) if d in q_modules)
        reach = transitive(m)
        tq = sorted(x for x in reach if x in q_modules)
        toks = Counter()
        for d in can_decls.get(m, []):
            for t in OBF_RE.findall(d["signature"] or ""):
                if t in q_leaf_name:
                    toks[t] += 1
        q_rows.append({
            "module": m, "relpath": modules[m]["relpath"],
            "primary_cluster": primary.get(m, "(none)"),
            "direct_Q_imports": ";".join(direct_q),
            "transitive_Q_modules": len(tq),
            "transitive_Q_list": ";".join(tq),
            "Q_leaves_in_signatures": ";".join(f"{t}={q_leaf_name[t]}:{c}" for t, c in sorted(toks.items()) if isinstance(q_leaf_name[t], str)),
        })

    con.close()

    # ---- write TSVs ----
    def write_tsv(path, rows, fields):
        lines = ["\t".join(fields)]
        for r in rows:
            vals = []
            for f in fields:
                v = r.get(f, "")
                if isinstance(v, dict):
                    v = ",".join(f"{k}={v[k]}" for k in sorted(v))
                vals.append(str(v).replace("\t", " ").replace("\n", " "))
            lines.append("\t".join(vals))
        path.write_text("\n".join(lines) + "\n")

    write_tsv(INDEX / "core_subnamespaces.tsv",
              sorted(ns_rows, key=lambda r: (r["root"], -r["variants"], r["ns_path"])),
              ["ns_path", "depth", "root", "canonical_decls", "kinds", "variants", "instances", "projects", "modules_primary", "example_relpath"])
    write_tsv(INDEX / "core_edges.tsv",
              [{"src_cluster": s, "dst_cluster": d, "distinct_src_modules": c} for (s, d), c in sorted(cedge.items(), key=lambda kv: (-kv[1], kv[0]))],
              ["src_cluster", "dst_cluster", "distinct_src_modules"])
    write_tsv(INDEX / "core_hubs.tsv", hub_rows,
              ["root", "rank", "module", "relpath", "rep_project", "indegree", "indegree_variant_rows", "topo_layer", "variants", "projects", "primary_cluster", "canonical_decls", "kinds"])
    write_tsv(INDEX / "core_boundary.tsv", boundary_rows,
              ["consumer_root", "core_root", "rank", "module", "relpath", "rep_project", "consumer_importers", "indegree", "topo_layer", "projects", "primary_cluster", "canonical_decls", "kinds"])
    write_tsv(INDEX / "core_declarations.tsv", decl_rows,
              ["root", "kind", "full_name", "decl_name", "base_name", "enclosing_namespace", "module", "relpath", "rep_project", "line_no", "signature"])
    write_tsv(INDEX / "core_exported_signatures.tsv", sig_rows,
              ["module", "relpath", "rep_project", "primary_cluster", "kind", "full_name", "base_name", "enclosing_namespace", "line_no", "signature"])
    write_tsv(INDEX / "core_q_usage.tsv", q_rows,
              ["module", "relpath", "primary_cluster", "direct_Q_imports", "transitive_Q_modules", "transitive_Q_list", "Q_leaves_in_signatures"])

    # ---- markdown summary ----
    def tbl(headers, rows):
        out = ["| " + " | ".join(headers) + " |", "|" + "|".join("---" for _ in headers) + "|"]
        out += ["| " + " | ".join(str(x) for x in r) + " |" for r in rows]
        return "\n".join(out)

    lines = [
        "# Core dump — w357961 / w387988 (Phase 3)",
        "",
        "Generated by `tools/dump_core.py` from `index/repo.sqlite` (canonical-variant declarations;",
        "union module graph; primary depth<=3 clusters — see the tool docstring for definitions).",
        "Signatures are the index's regex extracts (truncated at first `:=`); read source files for exact",
        "statements. Representative project = first project (sorted) containing the canonical variant.",
        "",
    ]
    for root in CORE_ROOTS:
        proj_union = 0
        for m in defining[root]:
            proj_union |= modules[m]["project_mask"]
        lines.append(f"## {root}")
        lines.append("")
        lines.append(f"- Modules defining declarations under root: {len(defining[root])}; projects (union mask): {bin(proj_union).count('1')}")
        lines.append(f"- Canonical distinct class/inductive/structure/abbrev declarations: "
                     f"{sum(1 for r in decl_rows if r['root']==root)} "
                     f"({Counter(r['kind'] for r in decl_rows if r['root']==root)})")
        lines.append("")
        lines.append("Depth-2 sub-namespaces (by variants):")
        lines.append("")
        d2 = [r for r in ns_rows if r["root"] == root and r["depth"] == 2]
        lines.append(tbl(["ns", "variants", "instances", "projects", "canonical_decls", "modules_primary", "kinds"],
                         [(r["ns_path"], r["variants"], r["instances"], r["projects"], r["canonical_decls"], r["modules_primary"], r["kinds"]) for r in sorted(d2, key=lambda x: (-x["variants"], x["ns_path"]))]))
        lines.append("")
        lines.append(f"Top 20 hubs defining `{root}`:")
        lines.append("")
        lines.append(tbl(["rank", "module", "indeg", "topo", "projects", "primary_cluster", "decls", "rep"],
                         [(r["rank"], r["module"], r["indegree"], r["topo_layer"], r["projects"], r["primary_cluster"], r["canonical_decls"], f"{r['rep_project']}:{r['relpath']}") for r in hub_rows if r["root"] == root and r["rank"] <= 20]))
        lines.append("")
    lines += ["## Sub-namespace dependency edges (depth<=3, top 80)", ""]
    lines.append(tbl(["src_cluster", "dst_cluster", "distinct_src_modules"],
                     [(s, d, c) for (s, d), c in sorted(cedge.items(), key=lambda kv: (-kv[1], kv[0]))[:80]]))
    lines += ["", "Full edge list: `index/core_edges.tsv`.", "", "## Export boundary (top 20 per consumer x core root)", ""]
    for consumer in CONSUMER_ROOTS:
        for root in CORE_ROOTS:
            lines.append(f"### primary `{consumer}` -> defining `{root}`")
            lines.append("")
            rows = [r for r in boundary_rows if r["consumer_root"] == consumer and r["core_root"] == root][:20]
            if rows:
                lines.append(tbl(["rank", "module", "importers", "indeg", "topo", "primary_cluster", "rep"],
                                 [(r["rank"], r["module"], r["consumer_importers"], r["indegree"], r["topo_layer"], r["primary_cluster"], f"{r['rep_project']}:{r['relpath']}") for r in rows]))
            else:
                lines.append("- none")
            lines.append("")
    lines += ["## Classes and inductives (canonical, distinct)", ""]
    for root in CORE_ROOTS:
        lines.append(f"### {root}")
        lines.append("")
        for r in decl_rows:
            if r["root"] == root and r["kind"] in ("class", "inductive"):
                lines.append(f"- `{r['kind']}` `{r['full_name']}` @ {r['rep_project']}:{r['relpath']}:{r['line_no']} :: {r['signature'][:240]}")
        lines.append("")
    lines.append("All structure/abbrev declarations (and the above) with full signatures: `index/core_declarations.tsv`.")
    lines.append("All declarations in hub/boundary modules: `index/core_exported_signatures.tsv`.")
    lines.append("Q imports/leaves per selected module: `index/core_q_usage.tsv`.")
    lines.append("")
    (INDEX / "core_dump.md").write_text("\n".join(lines) + "\n")

    print(f"wrote index/core_dump.md + 6 TSVs; hubs={len(hubs_by_root['w357961'])}+{len(hubs_by_root['w387988'])} "
          f"boundary_rows={len(boundary_rows)} decl_rows={len(decl_rows)} sig_rows={len(sig_rows)} sig_modules={len(sig_modules)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
