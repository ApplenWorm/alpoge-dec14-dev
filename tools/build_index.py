#!/usr/bin/env python3
"""Build index/repo.sqlite and structural reports from Arithmetic/.

Read-only with respect to Arithmetic/.  Deduplicates file contents by
(relpath, sha256), parses imports / declarations / namespace scopes from one
representative of each distinct variant, and emits:

  index/repo.sqlite
  index/summary.md
  index/top_modules.md
  index/namespace_hierarchy.md
  index/statement_dependencies.md
  index/statement_dependencies.tsv
  index/q_modules.tsv

Parser limits (documented, not hidden): declaration headers are recovered by a
line-oriented regex, signatures are truncated at the first ':=' and capped at
12 lines / 700 chars.  Declarations preceded on the same line by an attribute
are handled for single-line attributes only.  This is an index, not a Lean
elaborator substitute.
"""
from __future__ import annotations

import hashlib
import re
import sqlite3
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ARITH = ROOT / "Arithmetic"
INDEX = ROOT / "index"
DB_PATH = INDEX / "repo.sqlite"

OBF_RE = re.compile(r"\b[vw]\d{6}\b")
IMPORT_RE = re.compile(
    r"^[ \t]*(?:public[ \t]+|private[ \t]+)?import[ \t]+([A-Za-z0-9_.]+)", re.M
)
COMMAND_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]\n]*\][ \t]*)?"
    r"(?:(?:public|private|protected|noncomputable|partial|unsafe|irreducible)[ \t]+)*"
    r"(namespace|section|end|def|abbrev|structure|class|inductive|theorem|lemma|instance)\b"
    r"[ \t]*([^\s({:\[]+)?",
    re.M,
)
DECL_KINDS = {"def", "abbrev", "structure", "class", "inductive", "theorem", "lemma", "instance"}


def layer_of_module(module: str) -> str:
    head = module.split(".", 1)[0]
    if head in ("P", "Q", "R", "Statements"):
        return head
    return "root" if "." not in module else "external"


def popcount(x: int) -> int:
    return bin(x).count("1")


def hash_file(path: Path):
    data = path.read_bytes()
    return hashlib.sha256(data).hexdigest(), len(data)


def signature_for(lines: list[str], start_idx: int) -> str:
    parts: list[str] = []
    for j in range(start_idx, min(len(lines), start_idx + 12)):
        line = lines[j]
        if j > start_idx:
            stripped = line.strip()
            if not stripped or stripped.startswith("|") or stripped == "where":
                break
            if COMMAND_RE.match(line):
                break
        cut = line.find(":=")
        if cut >= 0:
            if line[:cut].strip():
                parts.append(line[:cut])
            break
        parts.append(line)
    sig = " ".join(" ".join(parts).split())
    return sig[:700]


def parse_variant(text: str):
    """Return (imports, decls, namespace_paths_seen, refs_counter)."""
    imports = IMPORT_RE.findall(text)
    lines = text.splitlines()
    # byte-free line offsets for match -> line number via cumulative lengths
    # (matches carry start offsets into `text`; compute line index by bisect
    # over line start offsets in characters)
    offsets = []
    pos = 0
    for ln in text.splitlines(True):
        offsets.append(pos)
        pos += len(ln)
    import bisect

    decls = []
    ns_seen: set[str] = set()
    stack: list[tuple[str, str]] = []  # (kind, name); name may be dotted or ''

    def enclosing() -> str:
        return ".".join(n for k, n in stack if k == "namespace" and n)

    for m in COMMAND_RE.finditer(text):
        kw = m.group(1)
        name = (m.group(2) or "").rstrip(".")
        line_idx = bisect.bisect_right(offsets, m.start()) - 1
        if kw == "namespace":
            if not name:
                continue
            stack.append(("namespace", name))
            ns_seen.add(enclosing())
        elif kw == "section":
            stack.append(("section", name))
        elif kw == "end":
            if name:
                # pop up to and including nearest matching scope
                for i in range(len(stack) - 1, -1, -1):
                    if stack[i][1] == name:
                        del stack[i:]
                        break
                else:
                    if stack:
                        stack.pop()
            elif stack:
                stack.pop()
        elif kw in DECL_KINDS:
            if not name or not (name[0].isalpha() or name[0] == "_"):
                continue
            decl_name = name
            enc = enclosing()
            full = f"{enc}.{decl_name}" if enc else decl_name
            decls.append(
                {
                    "full_name": full,
                    "decl_name": decl_name,
                    "base_name": decl_name.split(".")[-1],
                    "kind": kw,
                    "enclosing_namespace": enc,
                    "line_no": line_idx + 1,
                    "signature": signature_for(lines, line_idx),
                }
            )
            if enc:
                parts = enc.split(".")
                for i in range(1, len(parts) + 1):
                    ns_seen.add(".".join(parts[:i]))
    from collections import Counter

    refs = Counter(OBF_RE.findall(text))
    return imports, decls, ns_seen, refs


def main() -> int:
    t0 = time.time()
    INDEX.mkdir(parents=True, exist_ok=True)
    projects = sorted(p.name for p in ARITH.iterdir() if p.is_dir() and (p / "src").is_dir())
    proj_idx = {p: i for i, p in enumerate(projects)}
    print(f"projects ({len(projects)}): {', '.join(projects)}", flush=True)

    instances = []  # (project, relpath, module, path)
    for proj in projects:
        src = ARITH / proj / "src"
        for path in sorted(src.rglob("*.lean")):
            relpath = str(path.relative_to(src)).replace(os_sep(), "/")
            module = relpath[: -len(".lean")].replace("/", ".")
            instances.append((proj, relpath, module, path))
    print(f"file instances: {len(instances)}", flush=True)

    paths = [t[3] for t in instances]
    with ThreadPoolExecutor(max_workers=32) as ex:
        hashes = list(ex.map(hash_file, paths))
    print(f"hashed in {time.time()-t0:.1f}s", flush=True)

    # contents + variants aggregation
    contents: dict[str, dict] = {}
    variants: dict[tuple[str, str], dict] = {}
    files_rows = []
    for (proj, relpath, module, _path), (sha, size) in zip(instances, hashes):
        bit = 1 << proj_idx[proj]
        files_rows.append((proj, relpath, module, sha, size))
        c = contents.setdefault(
            sha,
            {
                "size": size,
                "relpaths": set(),
                "n_instances": 0,
                "project_mask": 0,
                "canonical_relpath": relpath,
                "canonical_project": proj,
            },
        )
        c["relpaths"].add(relpath)
        c["n_instances"] += 1
        c["project_mask"] |= bit
        if (relpath, proj) < (c["canonical_relpath"], c["canonical_project"]):
            c["canonical_relpath"], c["canonical_project"] = relpath, proj
        v = variants.setdefault(
            (relpath, sha),
            {
                "module": module,
                "size": size,
                "n_instances": 0,
                "project_mask": 0,
                "rep_path": ARITH / proj / "src" / relpath,
                "rep_project": proj,
            },
        )
        v["n_instances"] += 1
        v["project_mask"] |= bit
        if proj < v["rep_project"]:
            v["rep_project"], v["rep_path"] = proj, ARITH / proj / "src" / relpath
    print(
        f"unique contents: {len(contents)}  variants(relpath,sha): {len(variants)}  "
        f"unique relpaths: {len({r for r, _ in variants})}",
        flush=True,
    )

    # parse one representative per variant
    imports_rows = []
    decl_rows = []
    ns_summary: dict[str, dict] = {}
    symbol_refs: dict[str, dict] = {}
    decl_count_by_root: dict[str, int] = {}
    modules_defining_root: dict[str, set[str]] = {}
    variant_keys = sorted(variants.keys())
    for vi, (relpath, sha) in enumerate(variant_keys):
        v = variants[(relpath, sha)]
        text = v["rep_path"].read_text(errors="replace")
        imports, decls, ns_seen, refs = parse_variant(text)
        for dst in imports:
            imports_rows.append((relpath, sha, v["module"], dst, layer_of_module(dst)))
        for d in decls:
            decl_rows.append(
                (
                    d["full_name"],
                    d["decl_name"],
                    d["base_name"],
                    d["kind"],
                    d["enclosing_namespace"],
                    relpath,
                    sha,
                    v["module"],
                    d["line_no"],
                    d["signature"],
                )
            )
            root = d["enclosing_namespace"].split(".", 1)[0] if d["enclosing_namespace"] else "(root)"
            decl_count_by_root[root] = decl_count_by_root.get(root, 0) + 1
            modules_defining_root.setdefault(root, set()).add(v["module"])
        for ns in ns_seen:
            s = ns_summary.setdefault(
                ns,
                {
                    "parent": ".".join(ns.split(".")[:-1]),
                    "depth": ns.count(".") + 1,
                    "variant_count": 0,
                    "instance_count": 0,
                    "project_mask": 0,
                    "example_relpath": relpath,
                },
            )
            s["variant_count"] += 1
            s["instance_count"] += v["n_instances"]
            s["project_mask"] |= v["project_mask"]
            if relpath < s["example_relpath"]:
                s["example_relpath"] = relpath
        for sym, cnt in refs.items():
            r = symbol_refs.setdefault(
                sym,
                {
                    "refs_variants": 0,
                    "refs_instances": 0,
                    "variant_count": 0,
                    "project_mask": 0,
                    "example_relpath": relpath,
                },
            )
            r["refs_variants"] += cnt
            r["refs_instances"] += cnt * v["n_instances"]
            r["variant_count"] += 1
            r["project_mask"] |= v["project_mask"]
            if relpath < r["example_relpath"]:
                r["example_relpath"] = relpath
        if (vi + 1) % 10000 == 0:
            print(f"  parsed {vi+1}/{len(variant_keys)} variants ({time.time()-t0:.1f}s)", flush=True)
    # Deduplicate declaration rows on the PK (full_name, relpath, sha): the
    # same file can legitimately re-open a scope the regex parser collapses,
    # and generated files repeat templated names. Keep the first occurrence.
    deduped: dict[tuple, tuple] = {}
    dup_samples: list[tuple] = []
    for row in decl_rows:
        key = (row[0], row[5], row[6])
        if key in deduped:
            if len(dup_samples) < 5:
                dup_samples.append(row)
            continue
        deduped[key] = row
    n_decl_dups = len(decl_rows) - len(deduped)
    decl_rows = sorted(deduped.values())
    print(f"parsed: decl rows={len(decl_rows)} (dropped {n_decl_dups} PK duplicates; e.g. {dup_samples[:2]}) import rows={len(imports_rows)} ({time.time()-t0:.1f}s)", flush=True)

    # modules table data
    modules: dict[str, dict] = {}
    for (relpath, sha), v in variants.items():
        mod = v["module"]
        mm = modules.setdefault(
            mod,
            {
                "relpath": relpath,
                "layer": layer_of_module(mod),
                "n_variants": 0,
                "project_mask": 0,
                "canonical_sha": sha,
                "canonical_instances": -1,
            },
        )
        mm["n_variants"] += 1
        mm["project_mask"] |= v["project_mask"]
        if v["n_instances"] > mm["canonical_instances"] or (
            v["n_instances"] == mm["canonical_instances"] and sha < mm["canonical_sha"]
        ):
            mm["canonical_instances"] = v["n_instances"]
            mm["canonical_sha"] = sha
            mm["relpath"] = relpath

    # global module graph (union over variants): src_module -> internal dsts
    graph: dict[str, set[str]] = {m: set() for m in modules}
    indeg_variant: dict[str, int] = {m: 0 for m in modules}
    for _rel, _sha, src_mod, dst_mod, _layer in imports_rows:
        if dst_mod in graph:
            graph[src_mod].add(dst_mod)
            indeg_variant[dst_mod] += 1
    indeg_distinct: dict[str, int] = {m: 0 for m in modules}
    for src_mod, dsts in graph.items():
        for d in dsts:
            indeg_distinct[d] += 1

    # Topological layers on the CANONICAL-variant graph (one content per
    # module). The union graph above can contain spurious cycles formed by
    # mixing variants of the same module name across projects (notably
    # Statements/*, whose module names collide across projects); the canonical
    # graph is the one expected to be acyclic, as each of its edges exists in
    # a single real project.
    canonical_variant = {
        m: (mm["relpath"], mm["canonical_sha"]) for m, mm in modules.items()
    }
    graph_can: dict[str, set[str]] = {m: set() for m in modules}
    for rel, sha, src_mod, dst_mod, _layer in imports_rows:
        if dst_mod in graph_can and canonical_variant.get(src_mod) == (rel, sha):
            graph_can[src_mod].add(dst_mod)
    # topological layers: 0 = no internal deps, else 1+max(dep layers)
    dependents: dict[str, set[str]] = {m: set() for m in modules}
    remaining = {m: len(graph_can[m]) for m in modules}
    for src_mod, dsts in graph_can.items():
        for d in dsts:
            dependents[d].add(src_mod)
    from collections import deque

    topo_layer: dict[str, int] = {}
    queue = deque(sorted(m for m in modules if remaining[m] == 0))
    for m in queue:
        topo_layer[m] = 0
    while queue:
        node = queue.popleft()
        for dep_of in sorted(dependents[node]):
            cand = topo_layer[node] + 1
            if cand > topo_layer.get(dep_of, -1):
                topo_layer[dep_of] = cand
            remaining[dep_of] -= 1
            if remaining[dep_of] == 0:
                queue.append(dep_of)
    cycle_nodes = sorted(set(modules) - set(topo_layer))
    for m in cycle_nodes:
        topo_layer[m] = -1
    print(f"topo layers done; cycle/unplaced nodes: {len(cycle_nodes)}", flush=True)

    # per-Proved-file transitive dependency counts over the global graph
    proved_files = []
    for proj in projects:
        sdir = ARITH / proj / "src" / "Statements"
        if sdir.is_dir():
            for p in sorted(sdir.glob("*Proved*.lean")):
                relpath = f"Statements/{p.name}"
                proved_files.append((proj, relpath, relpath[:-5].replace("/", ".")))

    def closure(start: str):
        seen: set[str] = set()
        stack = [start]
        while stack:
            n = stack.pop()
            for d in graph.get(n, ()):  # internal deps only (graph keys)
                if d not in seen:
                    seen.add(d)
                    stack.append(d)
        return seen

    stmt_rows = []
    for proj, relpath, module in proved_files:
        cl = closure(module)
        by_layer = {k: sum(1 for m in cl if layer_of_module(m) == k) for k in ("P", "Q", "R", "Statements")}
        stmt_rows.append(
            {
                "project": proj,
                "file": relpath,
                "module": module,
                "direct_internal": len(graph.get(module, ())),
                "transitive_total": len(cl),
                "P": by_layer["P"],
                "Q": by_layer["Q"],
                "R": by_layer["R"],
                "Statements": by_layer["Statements"],
                "max_topo_layer": max((topo_layer.get(m, -1) for m in cl), default=-1),
            }
        )

    # ---- write sqlite ----
    if DB_PATH.exists():
        DB_PATH.unlink()
    con = sqlite3.connect(DB_PATH)
    cur = con.cursor()
    cur.executescript(
        """
        CREATE TABLE meta(key TEXT PRIMARY KEY, value TEXT);
        CREATE TABLE projects(name TEXT PRIMARY KEY, idx INTEGER);
        CREATE TABLE contents(sha256 TEXT PRIMARY KEY, size INTEGER, canonical_relpath TEXT,
            canonical_project TEXT, n_instances INTEGER, n_relpaths INTEGER, project_mask INTEGER);
        CREATE TABLE files(project TEXT, relpath TEXT, module TEXT, sha256 TEXT, size INTEGER,
            PRIMARY KEY(project, relpath));
        CREATE TABLE variants(relpath TEXT, sha256 TEXT, module TEXT, size INTEGER,
            n_instances INTEGER, project_mask INTEGER, PRIMARY KEY(relpath, sha256));
        CREATE TABLE modules(module TEXT PRIMARY KEY, relpath TEXT, layer TEXT, n_variants INTEGER,
            project_mask INTEGER, canonical_sha TEXT, topo_layer INTEGER);
        CREATE TABLE imports(src_relpath TEXT, src_sha256 TEXT, src_module TEXT, dst_module TEXT, dst_layer TEXT);
        CREATE TABLE declarations(full_name TEXT, decl_name TEXT, base_name TEXT, kind TEXT,
            enclosing_namespace TEXT, defined_in_relpath TEXT, defined_in_sha256 TEXT,
            defined_in_module TEXT, line_no INTEGER, signature TEXT,
            PRIMARY KEY(full_name, defined_in_relpath, defined_in_sha256));
        CREATE TABLE namespaces_summary(ns_path TEXT PRIMARY KEY, parent TEXT, depth INTEGER,
            variant_count INTEGER, instance_count INTEGER, project_mask INTEGER, example_relpath TEXT);
        CREATE TABLE symbol_refs(obf_id TEXT PRIMARY KEY, declared INTEGER, refs_variants INTEGER,
            refs_instances INTEGER, variant_count INTEGER, project_mask INTEGER, example_relpath TEXT);
        CREATE TABLE anchors(readable TEXT, readable_suffix TEXT, obfuscated TEXT, project TEXT,
            file TEXT, line_no INTEGER);
        """
    )
    cur.executemany("INSERT INTO projects VALUES (?,?)", [(p, proj_idx[p]) for p in projects])
    cur.executemany(
        "INSERT INTO contents VALUES (?,?,?,?,?,?,?)",
        [
            (sha, c["size"], c["canonical_relpath"], c["canonical_project"], c["n_instances"],
             len(c["relpaths"]), c["project_mask"])
            for sha, c in sorted(contents.items())
        ],
    )
    cur.executemany("INSERT INTO files VALUES (?,?,?,?,?)", files_rows)
    cur.executemany(
        "INSERT INTO variants VALUES (?,?,?,?,?,?)",
        [
            (rel, sha, v["module"], v["size"], v["n_instances"], v["project_mask"])
            for (rel, sha), v in sorted(variants.items())
        ],
    )
    cur.executemany(
        "INSERT INTO modules VALUES (?,?,?,?,?,?,?)",
        [
            (m, mm["relpath"], mm["layer"], mm["n_variants"], mm["project_mask"],
             mm["canonical_sha"], topo_layer.get(m, -1))
            for m, mm in sorted(modules.items())
        ],
    )
    cur.executemany("INSERT INTO imports VALUES (?,?,?,?,?)", imports_rows)
    cur.executemany("INSERT INTO declarations VALUES (?,?,?,?,?,?,?,?,?,?)", decl_rows)
    cur.executemany(
        "INSERT INTO namespaces_summary VALUES (?,?,?,?,?,?,?)",
        [
            (ns, s["parent"], s["depth"], s["variant_count"], s["instance_count"],
             s["project_mask"], s["example_relpath"])
            for ns, s in sorted(ns_summary.items())
        ],
    )
    declared_bases = {d[2] for d in decl_rows if OBF_RE.fullmatch(d[2] or "")}
    cur.executemany(
        "INSERT INTO symbol_refs VALUES (?,?,?,?,?,?,?)",
        [
            (sym, 1 if sym in declared_bases else 0, r["refs_variants"], r["refs_instances"],
             r["variant_count"], r["project_mask"], r["example_relpath"])
            for sym, r in sorted(symbol_refs.items())
        ],
    )
    meta = {
        "built_at_utc": datetime.now(timezone.utc).isoformat(),
        "builder": "tools/build_index.py",
        "note": "declarations/signatures from line-oriented regex parser; see docs/method-and-scope.md",
        "file_instances": str(len(instances)),
        "unique_contents": str(len(contents)),
        "variants_relpath_sha": str(len(variants)),
        "unplaced_topo_nodes": str(len(cycle_nodes)),
        "duplicate_declaration_rows_dropped": str(n_decl_dups),
    }
    cur.executemany("INSERT INTO meta VALUES (?,?)", sorted(meta.items()))
    for tbl, col in [
        ("imports", "src_module"), ("imports", "dst_module"),
        ("declarations", "base_name"), ("declarations", "enclosing_namespace"),
        ("declarations", "defined_in_module"), ("declarations", "kind"),
        ("files", "sha256"), ("files", "module"), ("modules", "layer"), ("modules", "topo_layer"),
    ]:
        cur.execute(f"CREATE INDEX idx_{tbl}_{col} ON {tbl}({col})")
    con.commit()
    con.close()
    print(f"sqlite written ({time.time()-t0:.1f}s)", flush=True)

    # ---- reports ----
    top_global = sorted(modules, key=lambda m: (-indeg_distinct[m], -indeg_variant[m], m))[:100]

    def md_table(headers, rows):
        out = ["| " + " | ".join(headers) + " |", "|" + "|".join("---" for _ in headers) + "|"]
        out += ["| " + " | ".join(str(x) for x in r) + " |" for r in rows]
        return "\n".join(out)

    kind_counts: dict[str, int] = {}
    for d in decl_rows:
        kind_counts[d[3]] = kind_counts.get(d[3], 0) + 1
    layer_mod_counts: dict[str, int] = {}
    for mm in modules.values():
        layer_mod_counts[mm["layer"]] = layer_mod_counts.get(mm["layer"], 0) + 1
    layer_file_counts: dict[str, int] = {}
    for _proj, _rel, mod, _sha, _sz in files_rows:
        k = layer_of_module(mod)
        layer_file_counts[k] = layer_file_counts.get(k, 0) + 1

    summary = f"""# Index summary

Built by `tools/build_index.py` from `Arithmetic/` (read-only). Database: `index/repo.sqlite`.
Parser: line-oriented regex (imports, namespace/section scope stack, declaration headers
truncated at first `:=`); see `docs/method-and-scope.md` for limits. This file regenerates.

## Corpus

- Projects: {len(projects)} ({", ".join(projects)})
- File instances: {len(instances)}
- Unique contents (sha256): {len(contents)}
- Distinct (relpath, sha256) variants: {len(variants)}
- Distinct relpaths: {len({r for r, _ in variants})}
- Distinct modules: {len(modules)}
- Declaration rows across variants: {len(decl_rows)}
- Import rows across variants: {len(imports_rows)}
- Distinct obfuscated ids referenced: {len(symbol_refs)} ({sum(1 for s in declared_bases if s in symbol_refs)} also declared as a base name somewhere)
- Unplaced topo nodes (cycles or unresolved): {len(cycle_nodes)}

## Files / modules by layer

{md_table(["layer", "file instances", "distinct modules"], [(k, layer_file_counts.get(k,0), layer_mod_counts.get(k,0)) for k in sorted(set(layer_file_counts)|set(layer_mod_counts))])}

## Declaration kinds (across distinct variants)

{md_table(["kind", "rows"], [(k, kind_counts[k]) for k in sorted(kind_counts, key=lambda k:-kind_counts[k])])}

## Dominant declaration roots (by enclosing-namespace root, across variants)

{md_table(["root", "declaration rows", "modules defining under root"], [(r, decl_count_by_root[r], len(modules_defining_root.get(r,set()))) for r in sorted(decl_count_by_root, key=lambda r:-decl_count_by_root[r])[:25]])}

## Topological layers (module graph, internal edges only)

Layer 0 = no internal imports. Values are 1+max(dep layers), computed on the canonical-variant
module graph (one content per module; see `docs/method-and-scope.md`). Range here:
{min(topo_layer.values()) if topo_layer else '-'}..{max(topo_layer.values()) if topo_layer else '-'}.

{md_table(["topo_layer", "modules"], [(l, sum(1 for v in topo_layer.values() if v==l)) for l in sorted(set(topo_layer.values()))])}

## Notes

- Cross-project deduplication is by content hash, so a module present unchanged in 15 projects
  is parsed once and weighted by instance counts in `symbol_refs` / `namespaces_summary`.
- The global module graph unions edges over variants of a module; per-variant edges are kept
  in the `imports` table (`src_relpath`, `src_sha256`).
- Statement dependency counts use that unioned graph; see `statement_dependencies.md`.
"""
    (INDEX / "summary.md").write_text(summary)

    top_lines = ["# Top modules by in-degree", "",
                 "In-degree = number of distinct source modules importing the module in the unioned",
                 "module graph (`P`/`Q`/`R`/`Statements`); variant count counts distinct file variants.", "",
                 "## Global top 100", "",
                 md_table(["rank", "module", "layer", "topo_layer", "indegree_distinct_src", "imports_from_variants", "variants", "projects"],
                          [(i+1, m, modules[m]["layer"], topo_layer.get(m,-1), indeg_distinct[m], indeg_variant[m], modules[m]["n_variants"], popcount(modules[m]["project_mask"])) for i, m in enumerate(top_global)])]
    for root in ("w357961", "w387988", "w439130"):
        cand = modules_defining_root.get(root, set())
        ranked = sorted(cand, key=lambda m: (-indeg_distinct[m], -indeg_variant[m], m))[:100]
        top_lines += ["", f"## Top 100 modules defining declarations under `{root}` ({len(cand)} modules)", "",
                      md_table(["rank", "module", "indegree_distinct_src", "imports_from_variants"],
                               [(i+1, m, indeg_distinct[m], indeg_variant[m]) for i, m in enumerate(ranked)])]
    (INDEX / "top_modules.md").write_text("\n".join(top_lines) + "\n")

    # namespace hierarchy depth<=3
    children: dict[str, list[str]] = {}
    for ns, s in ns_summary.items():
        children.setdefault(s["parent"], []).append(ns)
    hier = ["# Namespace hierarchy (depth ≤ 3)", "",
            "Counts are distinct variants in which the namespace appears (explicit `namespace` or as a",
            "prefix of a declaration's enclosing namespace); projects = project-mask popcount.", ""]
    def emit(parent: str, depth: int):
        kids = sorted(children.get(parent, []), key=lambda n: (-ns_summary[n]["variant_count"], n))
        for ns in kids:
            s = ns_summary[ns]
            hier.append(f"{'  '*(depth-1)}- `{ns}` — variants {s['variant_count']}, instances {s['instance_count']}, projects {popcount(s['project_mask'])}, e.g. `{s['example_relpath']}`")
            if depth < 3:
                emit(ns, depth + 1)
    emit("", 1)
    (INDEX / "namespace_hierarchy.md").write_text("\n".join(hier) + "\n")

    stmt_md = ["# Per-statement transitive dependency counts", "",
               "One row per `*Proved*.lean` file (56 files). Counts are distinct internal modules in the",
               "transitive closure over the unioned module graph starting at the Proved file's module.", "",
               md_table(["project", "proved_file", "direct_internal", "transitive_total", "P", "Q", "R", "Statements", "max_topo_layer"],
                        [(r["project"], f"`{r['file']}`", r["direct_internal"], r["transitive_total"], r["P"], r["Q"], r["R"], r["Statements"], r["max_topo_layer"]) for r in sorted(stmt_rows, key=lambda r:(r["project"], r["file"]))])]
    (INDEX / "statement_dependencies.md").write_text("\n".join(stmt_md) + "\n")
    tsv = ["project\tfile\tmodule\tdirect_internal\ttransitive_total\tP\tQ\tR\tStatements\tmax_topo_layer"]
    for r in sorted(stmt_rows, key=lambda r: (r["project"], r["file"])):
        tsv.append("\t".join(str(r[k]) for k in ("project","file","module","direct_internal","transitive_total","P","Q","R","Statements","max_topo_layer")))
    (INDEX / "statement_dependencies.tsv").write_text("\n".join(tsv) + "\n")

    # Q topology for Phase 2
    qmods = sorted((m for m in modules if m.startswith("Q.")), key=lambda m: (topo_layer.get(m, 9999), m))
    decl_by_module_variant = {}
    for d in decl_rows:
        key = (d[5], d[6])
        decl_by_module_variant[key] = decl_by_module_variant.get(key, 0) + 1
    qlines = ["module\trelpath\ttopo_layer\tvariants\tprojects\tdirect_Q_imports\tdirect_internal_imports\tdecls_canonical_variant\tcanonical_sha"]
    for m in qmods:
        mm = modules[m]
        rel = mm["relpath"]
        decls_can = decl_by_module_variant.get((rel, mm["canonical_sha"]), 0)
        direct_all = sorted(graph_can.get(m, ()))
        direct_q = sorted(d for d in direct_all if d.startswith("Q."))
        qlines.append("\t".join(map(str, [m, rel, topo_layer.get(m, -1), mm["n_variants"], popcount(mm["project_mask"]),
                                          ";".join(direct_q), len(direct_all), decls_can, mm["canonical_sha"][:12]])))
    (INDEX / "q_modules.tsv").write_text("\n".join(qlines) + "\n")

    print(f"reports written; total {time.time()-t0:.1f}s", flush=True)
    return 0


def os_sep() -> str:
    import os
    return os.sep


if __name__ == "__main__":
    sys.exit(main())
