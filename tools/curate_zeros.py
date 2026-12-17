#!/usr/bin/env python3
"""Apply the hand-curated project-zeros spine names from tools/zeros_names.py.

Phase 6A counterpart of tools/curate_q.py / tools/curate_core.py / tools/curate_p12.py.  Reads all
content variants of the declarations of the modules in MODULE_NAMES
(index/repo.sqlite), resolves a readable full name for every declaration
(longest curated namespace prefix over the full name, then the leaf rename),
and merges into maps/namespaces.json, maps/symbols.json, maps/modules.json.

Merge rules (anchors, Q and core stay authoritative):
  * entries written by this tool (source "zeros") are regenerated: stale ones
    are pruned and current ones overwritten idempotently;
  * anchor-exact, Q-curated (source "file") and core-curated (source "core")
    entries are never overwritten (zeros alternatives are recorded).

Writes index/zeros_curation.md.  Exits nonzero on missing names, full-name
collisions, namespace gaps, namespace readable-path collisions or module
coverage mismatches against the locked SCOPE_MODULES.
"""
from __future__ import annotations

import json
import re
import sqlite3
import sys
from collections import Counter, defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from zeros_names import (  # noqa: E402
    FULL_NAMES,
    LEAF_NAMES,
    MODULE_NAMES,
    NAMESPACE_NAMES,
    SCOPE_MODULES,
)

ROOT = Path(__file__).resolve().parent.parent
INDEX = ROOT / "index"
MAPS = ROOT / "maps"
DB_PATH = INDEX / "repo.sqlite"
OBF_RE = re.compile(r"[vw]\d{6}")


def load_json(path: Path) -> dict:
    return json.loads(path.read_text()) if path.exists() else {}


def dump_json(path: Path, obj) -> None:
    path.write_text(json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False) + "\n")


def readable_full(full_name: str, leaf_name: str | None) -> str:
    """Longest curated namespace prefix of the full name, then the leaf rename."""
    parts = full_name.split(".")
    for i in range(len(parts) - 1, 0, -1):  # the full name itself is never a namespace
        prefix = ".".join(parts[:i])
        if prefix in NAMESPACE_NAMES:
            rest = parts[i:]
            if leaf_name is not None:
                rest[-1] = leaf_name
            return ".".join([NAMESPACE_NAMES[prefix][0]] + rest)
    return ".".join(parts[:-1] + [leaf_name]) if leaf_name is not None else full_name


def is_protected(entry: dict | None) -> str | None:
    if not entry:
        return None
    if entry.get("source") == "zeros":
        return None  # ours: regenerate
    if entry.get("source") == "anchor" and entry.get("confidence") == "exact":
        return "anchor-exact"
    if entry.get("source") == "file":
        return "Q-curated"
    if entry.get("source") == "core":
        return "core-curated"
    if entry.get("source") not in ("anchor", "seed", "file", None):
        return f"curated({entry.get('source')})"
    return None


def main() -> int:
    if not DB_PATH.exists():
        print("error: index/repo.sqlite missing; run tools/build_index.py first", file=sys.stderr)
        return 1
    con = sqlite3.connect(DB_PATH)
    con.row_factory = sqlite3.Row
    mod_info = {r["module"]: dict(r) for r in con.execute("SELECT * FROM modules")}
    mod_absent = sorted(set(MODULE_NAMES) - set(mod_info))
    if mod_absent:
        print(f"error: MODULE_NAMES mentions modules absent from the database: {mod_absent}", file=sys.stderr)
        return 1

    decls = []
    for module in sorted(MODULE_NAMES):
        info = mod_info[module]
        shas = [r[0] for r in con.execute(
            "SELECT DISTINCT defined_in_sha256 FROM declarations WHERE defined_in_relpath=?",
            (info["relpath"],))]
        for sha in shas:
            for row in con.execute(
                "SELECT full_name, decl_name, base_name, kind, enclosing_namespace, line_no, signature "
                "FROM declarations WHERE defined_in_relpath=? AND defined_in_sha256=? ORDER BY line_no",
                (info["relpath"], sha),
            ):
                decls.append({"module": module, "relpath": info["relpath"], "sha": sha[:8], **dict(row)})
    con.close()
    print(f"all-variant project-zeros spine declarations: {len(decls)} across {len(MODULE_NAMES)} modules")

    missing = []
    unused_full = set(FULL_NAMES)
    by_leaf: dict[str, list[dict]] = defaultdict(list)
    readable_leaf_decls = []
    proposed_full: dict[str, str] = {}
    for d in decls:
        leaf = d["base_name"]
        if OBF_RE.fullmatch(leaf or ""):
            if d["full_name"] in FULL_NAMES:
                name, conf = FULL_NAMES[d["full_name"]]
                unused_full.discard(d["full_name"])
            elif leaf in LEAF_NAMES:
                name, conf, _note = LEAF_NAMES[leaf]
            else:
                missing.append(d)
                continue
            d = {**d, "proposed": name, "proposed_conf": conf}
            by_leaf[leaf].append(d)
            proposed_full[d["full_name"]] = readable_full(d["full_name"], name)
        else:
            readable_leaf_decls.append(d)
            proposed_full[d["full_name"]] = readable_full(d["full_name"], None)

    if missing:
        print(f"\nMISSING names for {len(missing)} declarations:")
        for d in missing[:120]:
            print(f"  {d['module']} {d['relpath']}:{d['line_no']} {d['kind']} {d['full_name']}")
    if unused_full:
        print(f"\nWARNING unused FULL_NAMES overrides ({len(unused_full)}): {sorted(unused_full)}")

    rev: dict[str, list[str]] = defaultdict(list)
    for obf_full, read_full in proposed_full.items():
        rev[read_full].append(obf_full)
    collisions = {k: sorted(v) for k, v in rev.items() if len(v) > 1}
    if collisions:
        print(f"\nCOLLISIONS ({len(collisions)}):")
        for k in sorted(collisions):
            print(f"  {k} <= {collisions[k]}")

    namespaces = load_json(MAPS / "namespaces.json")
    known_ns = set(NAMESPACE_NAMES) | {k for k, v in namespaces.items() if is_protected(v)}
    all_ns = set()
    for d in decls:
        enc = d["enclosing_namespace"]
        if enc:
            parts = enc.split(".")
            for i in range(1, len(parts) + 1):
                all_ns.add(".".join(parts[:i]))
    ns_missing = sorted(n for n in all_ns if n not in known_ns)
    if ns_missing:
        print(f"\nMISSING namespace names ({len(ns_missing)}): {ns_missing}")

    mod_missing = sorted(set(SCOPE_MODULES) - set(MODULE_NAMES))
    mod_extra = sorted(set(MODULE_NAMES) - set(SCOPE_MODULES))
    if mod_missing or mod_extra:
        print(f"\nMODULE coverage vs SCOPE_MODULES: missing={mod_missing} extra={mod_extra}")

    # ---- merge symbols ----
    symbols = load_json(MAPS / "symbols.json")
    live_leaves = set(by_leaf)
    symbols = {k: v for k, v in symbols.items()
               if not (isinstance(v, dict) and v.get("source") == "zeros" and k not in live_leaves)}
    kept = []
    contested = {}
    for leaf in sorted(by_leaf):
        ds = by_leaf[leaf]
        proposals = Counter(d["proposed"] for d in ds)
        is_contested = len(proposals) > 1
        if is_contested:
            contested[leaf] = {p: sorted({d["full_name"] for d in ds if d["proposed"] == p}) for p in proposals}
        primary_name = proposals.most_common(1)[0][0]
        kinds = Counter(d["kind"] for d in ds)
        ns_counter = Counter(d["enclosing_namespace"] for d in ds)
        confs = Counter(d["proposed_conf"] for d in ds if d["proposed"] == primary_name)
        confidence = confs.most_common(1)[0][0] if confs else "medium"
        if is_contested:
            confidence = "medium"
        ctx_lines = []
        seen_full = set()
        for d in sorted(ds, key=lambda x: (x["full_name"], x["module"])):
            if d["full_name"] in seen_full:
                continue
            seen_full.add(d["full_name"])
            ctx_lines.append(
                f"{d['full_name']} ({d['kind']}, {d['module']}, {d['relpath']}:{d['line_no']}) -> {d['proposed']}")
        entry = {
            "name": primary_name,
            "kind": kinds.most_common(1)[0][0],
            "kinds": sorted(kinds),
            "namespace": ns_counter.most_common(1)[0][0],
            "namespaces": sorted(ns_counter),
            "defined_in": sorted({d["relpath"] for d in ds})[0],
            "defined_in_relpaths": sorted({d["relpath"] for d in ds}),
            "defined_in_modules": sorted({d["module"] for d in ds}),
            "confidence": confidence,
            "source": "zeros",
            "notes": "project-zeros spine name from definition/statement (tools/zeros_names.py). Contexts: " + "; ".join(ctx_lines[:12]),
        }
        if is_contested:
            entry["alternatives"] = sorted(proposals)
            entry["notes"] += " CONTESTED leaf: proposed name differs by namespace; use the full-path context."
        existing = symbols.get(leaf)
        why = is_protected(existing)
        if why:
            if existing.get("name") != primary_name or is_contested:
                kept.append(f"{leaf}: kept {why} {existing.get('name')!r} over zeros proposal {primary_name!r} (contested={is_contested})")
                existing = dict(existing)
                existing["zeros_alternatives"] = {d["full_name"]: d["proposed"] for d in ds}
                symbols[leaf] = existing
            continue
        symbols[leaf] = entry

    # ---- merge namespaces ----
    namespaces = {k: v for k, v in namespaces.items()
                  if not (isinstance(v, dict) and v.get("source") == "zeros" and k not in NAMESPACE_NAMES)}
    ns_paths = defaultdict(list)
    for path in sorted(NAMESPACE_NAMES):
        readable, conf = NAMESPACE_NAMES[path]
        existing = namespaces.get(path)
        why = is_protected(existing)
        if why:
            if existing.get("name") != readable:
                kept.append(f"namespace {path}: kept {why} {existing.get('name')!r} over zeros proposal {readable!r}")
            continue
        ns_paths[readable].append(path)
        namespaces[path] = {
            "name": readable,
            "confidence": conf,
            "source": "zeros",
            "notes": "project-zeros namespace; readable path is a descriptive proposal.",
        }
    ns_collisions = {k: v for k, v in ns_paths.items() if len(v) > 1}
    if ns_collisions:
        print(f"\nNAMESPACE readable-path COLLISIONS ({len(ns_collisions)}):")
        for k in sorted(ns_collisions):
            print(f"  {k} <= {ns_collisions[k]}")

    # ---- merge modules ----
    modules_map = load_json(MAPS / "modules.json")
    modules_map = {k: v for k, v in modules_map.items()
                   if not (isinstance(v, dict) and v.get("source") == "zeros" and k not in MODULE_NAMES)}
    for module in sorted(MODULE_NAMES):
        existing = modules_map.get(module)
        why = is_protected(existing)
        if why:
            kept.append(f"module {module}: kept {why} entry")
            continue
        path, summary, conf = MODULE_NAMES[module]
        info = mod_info[module]
        modules_map[module] = {
            "path": path,
            "summary": summary,
            "confidence": conf,
            "source": "zeros",
            "relpath": info["relpath"],
            "topo_layer": info["topo_layer"],
            "variants": info["n_variants"],
            "projects": bin(info["project_mask"]).count("1"),
        }

    dump_json(MAPS / "symbols.json", symbols)
    dump_json(MAPS / "namespaces.json", namespaces)
    dump_json(MAPS / "modules.json", modules_map)

    lines = [
        "# project-zeros spine curation report",
        "",
        "Generated by `tools/curate_zeros.py` from `tools/zeros_names.py` (hand-curated, source=zeros).",
        "",
        f"- Selected modules: {len(MODULE_NAMES)}",
        f"- Spine declarations across all content variants: {len(decls)}",
        f"- Obfuscated-leaf declarations named: {sum(len(v) for v in by_leaf.values())} ({len(by_leaf)} distinct leaves)",
        f"- Readable-leaf declarations (name already in source): {len(readable_leaf_decls)}",
        f"- Missing names: {len(missing)}",
        f"- Full-name collisions: {len(collisions)}",
        f"- Namespace readable-path collisions: {len(ns_collisions)}",
        f"- Contested leaves (name differs by namespace): {len(contested)}",
        f"- Namespace coverage missing: {len(ns_missing)}",
        f"- Module coverage vs locked scope: missing={len(mod_missing)}, extra={len(mod_extra)}",
        "",
        "## Modules covered",
        "",
    ]
    for module in sorted(MODULE_NAMES):
        n = sum(1 for d in decls if d["module"] == module)
        lines.append(f"- `{module}` ({mod_info[module]['relpath']}): {n} declaration rows -> `{MODULE_NAMES[module][0]}`")
    lines += ["", "## Contested leaves", ""]
    lines += [f"- `{leaf}`: {contested[leaf]}" for leaf in sorted(contested)] if contested else ["- none"]
    lines += ["", "## Anchor/Q/Core entries kept (not overwritten)", ""]
    lines += [f"- {c}" for c in kept] if kept else ["- none"]
    if ns_missing:
        lines += ["", "## Missing namespaces", ""] + [f"- `{n}`" for n in ns_missing]
    if ns_collisions:
        lines += ["", "## Namespace readable-path collisions", ""] + [f"- `{k}` <= {v}" for k, v in sorted(ns_collisions.items())]
    if missing:
        lines += ["", "## Missing declarations", ""]
        lines += [f"- {d['module']} {d['relpath']}:{d['line_no']} {d['kind']} {d['full_name']}" for d in missing]
    if collisions:
        lines += ["", "## Collisions", ""]
        lines += [f"- `{k}` <= {collisions[k]}" for k in sorted(collisions)]
    (INDEX / "zeros_curation.md").write_text("\n".join(lines) + "\n")
    print(f"wrote maps (symbols {len(symbols)}, namespaces {len(namespaces)}, modules {len(modules_map)}); "
          f"contested={len(contested)} kept={len(kept)}")
    for c in kept:
        print(f"  kept: {c}")
    ok = (not missing and not collisions and not ns_missing and not mod_missing
          and not mod_extra and not ns_collisions and not unused_full)
    print("OK" if ok else "FAILED checks (see above / index/zeros_curation.md)")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
