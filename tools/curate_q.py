#!/usr/bin/env python3
"""Apply the hand-curated Q/ names from tools/q_names.py to maps/*.json.

Reads canonical-variant Q declarations from index/repo.sqlite, proposes a
readable leaf name for every obfuscated-leaf declaration, groups by leaf
(flagging contested leaves whose proposed name differs by namespace), checks
full-name collisions, and merges into maps/namespaces.json, maps/symbols.json
and maps/modules.json without overwriting anchor-exact or manually curated
entries.  Writes index/q_curation.md.  Exits nonzero on missing names or
collisions.
"""
from __future__ import annotations

import json
import re
import sqlite3
import sys
from collections import Counter, defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from q_names import FULL_NAMES, LEAF_NAMES, MODULE_NAMES, NAMESPACE_NAMES  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
INDEX = ROOT / "index"
MAPS = ROOT / "maps"
DB_PATH = INDEX / "repo.sqlite"
OBF_RE = re.compile(r"[vw]\d{6}")


def load_json(path: Path) -> dict:
    return json.loads(path.read_text()) if path.exists() else {}


def dump_json(path: Path, obj) -> None:
    path.write_text(json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False) + "\n")


def main() -> int:
    if not DB_PATH.exists():
        print("error: index/repo.sqlite missing; run tools/build_index.py first", file=sys.stderr)
        return 1
    con = sqlite3.connect(DB_PATH)
    qmodules = {}
    for module, relpath, nvar, pmask, csha, topo in con.execute(
        "SELECT module, relpath, n_variants, project_mask, canonical_sha, topo_layer FROM modules WHERE layer='Q'"
    ):
        qmodules[module] = {"relpath": relpath, "n_variants": nvar, "project_mask": pmask,
                            "canonical_sha": csha, "topo_layer": topo}
    decls = []
    for module, info in sorted(qmodules.items()):
        # All content variants (majority projects and the alternate
        # project-zilber-pink/project-zeros texts), so alt-only private
        # helpers are named too.
        shas = [r[0] for r in con.execute(
            "SELECT DISTINCT defined_in_sha256 FROM declarations WHERE defined_in_relpath=?",
            (info["relpath"],))]
        for sha in shas:
            for row in con.execute(
                "SELECT full_name, decl_name, base_name, kind, enclosing_namespace, line_no, signature "
                "FROM declarations WHERE defined_in_relpath=? AND defined_in_sha256=? ORDER BY line_no",
                (info["relpath"], sha),
            ):
                decls.append({"module": module, "relpath": info["relpath"], "sha": sha[:8], **dict(
                    zip(["full_name", "decl_name", "base_name", "kind", "enclosing_namespace", "line_no", "signature"], row))})
    con.close()
    print(f"all-variant Q declarations: {len(decls)} across {len(qmodules)} modules")

    leaf_table = {k: v for k, v in LEAF_NAMES.items() if "PLACEHOLDER" not in k}
    missing = []
    unused_full = set(FULL_NAMES)
    by_leaf: dict[str, list[dict]] = defaultdict(list)
    readable_leaf_decls = []
    proposed_full: dict[str, str] = {}   # obf full -> readable full (for collision check)
    ns_readable = {k: v[0] for k, v in NAMESPACE_NAMES.items()}
    for d in decls:
        leaf = d["base_name"]
        enc = d["enclosing_namespace"]
        rns = ns_readable.get(enc, enc)  # fallback: obfuscated ns (flagged below via ns coverage)
        if OBF_RE.fullmatch(leaf or ""):
            if d["full_name"] in FULL_NAMES:
                name, conf = FULL_NAMES[d["full_name"]]
                unused_full.discard(d["full_name"])
            elif leaf in leaf_table:
                name, conf, _note = leaf_table[leaf]
            else:
                missing.append(d)
                continue
            d = {**d, "proposed": name, "proposed_conf": conf}
            by_leaf[leaf].append(d)
            parts = d["decl_name"].split(".")
            parts[-1] = name
            readable_decl = ".".join(parts)
            proposed_full[d["full_name"]] = f"{rns}.{readable_decl}" if rns else readable_decl
        else:
            readable_leaf_decls.append(d)
            parts = d["decl_name"].split(".")
            readable_decl = d["decl_name"]
            proposed_full[d["full_name"]] = f"{rns}.{readable_decl}" if rns else readable_decl
    if missing:
        print(f"\nMISSING names for {len(missing)} declarations:")
        for d in missing:
            print(f"  {d['module']} {d['relpath']}:{d['line_no']} {d['kind']} {d['full_name']}")
    if unused_full:
        print(f"\nWARNING unused FULL_NAMES overrides ({len(unused_full)}): {sorted(unused_full)}")

    # collisions on proposed readable full names
    rev: dict[str, list[str]] = defaultdict(list)
    for obf_full, read_full in proposed_full.items():
        rev[read_full].append(obf_full)
    collisions = {k: sorted(v) for k, v in rev.items() if len(v) > 1}
    if collisions:
        print(f"\nCOLLISIONS ({len(collisions)}):")
        for k in sorted(collisions):
            print(f"  {k} <= {collisions[k]}")

    # namespace coverage
    all_ns = set()
    for d in decls:
        enc = d["enclosing_namespace"]
        if enc:
            parts = enc.split(".")
            for i in range(1, len(parts) + 1):
                all_ns.add(".".join(parts[:i]))
    ns_missing = sorted(n for n in all_ns if n not in NAMESPACE_NAMES)
    if ns_missing:
        print(f"\nMISSING namespace names: {ns_missing}")

    # modules coverage
    mod_missing = sorted(set(qmodules) - set(MODULE_NAMES))
    mod_extra = sorted(set(MODULE_NAMES) - set(qmodules))
    if mod_missing or mod_extra:
        print(f"\nMODULE coverage: missing={mod_missing} extra={mod_extra}")

    # ---- merge symbols ----
    symbols = load_json(MAPS / "symbols.json")
    anchor_conflicts = []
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
        primary_ns = ns_counter.most_common(1)[0][0]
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
                f"{d['full_name']} ({d['kind']}, {d['module']}, {d['relpath']}:{d['line_no']}) -> {d['proposed']}"
            )
        entry = {
            "name": primary_name,
            "kind": kinds.most_common(1)[0][0],
            "kinds": sorted(kinds),
            "namespace": primary_ns,
            "namespaces": sorted(ns_counter),
            "defined_in": sorted({d["relpath"] for d in ds})[0],
            "defined_in_relpaths": sorted({d["relpath"] for d in ds}),
            "defined_in_modules": sorted({d["module"] for d in ds}),
            "confidence": confidence,
            "source": "file",
            "notes": "Q curated name from definition/statement (tools/q_names.py). Contexts: " + "; ".join(ctx_lines[:12]),
        }
        if is_contested:
            entry["alternatives"] = sorted(proposals)
            entry["notes"] += " CONTESTED leaf: proposed name differs by namespace; use the full-path context."
        existing = symbols.get(leaf)
        if existing and existing.get("source") == "anchor" and existing.get("confidence") == "exact":
            if existing.get("name") != primary_name or is_contested:
                anchor_conflicts.append(
                    f"{leaf}: anchor name {existing.get('name')!r} vs Q proposal {primary_name!r} (contested={is_contested}); kept anchor"
                )
                existing = dict(existing)
                existing["q_alternatives"] = {d["full_name"]: d["proposed"] for d in ds}
                symbols[leaf] = existing
            continue
        if existing and existing.get("source") not in ("anchor", "seed", "file", None):
            anchor_conflicts.append(f"{leaf}: kept curated {existing.get('name')!r} over Q proposal {primary_name!r}")
            continue
        symbols[leaf] = entry

    # ---- merge namespaces ----
    namespaces = load_json(MAPS / "namespaces.json")
    for path in sorted(NAMESPACE_NAMES):
        readable, conf = NAMESPACE_NAMES[path]
        existing = namespaces.get(path)
        if existing and existing.get("source") not in ("anchor", "seed", "file", None):
            anchor_conflicts.append(f"namespace {path}: kept curated {existing.get('name')!r}")
            continue
        if existing and existing.get("source") == "anchor" and existing.get("confidence") == "exact":
            if existing.get("name") != readable:
                anchor_conflicts.append(
                    f"namespace {path}: anchor {existing.get('name')!r} vs Q proposal {readable!r}; kept anchor"
                )
            continue
        namespaces[path] = {
            "name": readable,
            "confidence": conf,
            "source": "file",
            "notes": "Q namespace; readable path is descriptive/invented unless the source segment was already readable (Comp, W, M).",
        }

    # ---- merge modules ----
    modules_map = load_json(MAPS / "modules.json")
    for module in sorted(set(qmodules) & set(MODULE_NAMES)):
        existing = modules_map.get(module)
        if existing and existing.get("source") not in ("file", None):
            anchor_conflicts.append(f"module {module}: kept curated entry")
            continue
        path, summary, conf = MODULE_NAMES[module]
        info = qmodules[module]
        modules_map[module] = {
            "path": path,
            "summary": summary,
            "confidence": conf,
            "source": "file",
            "relpath": info["relpath"],
            "topo_layer": info["topo_layer"],
            "variants": info["n_variants"],
            "projects": bin(info["project_mask"]).count("1"),
        }

    dump_json(MAPS / "symbols.json", symbols)
    dump_json(MAPS / "namespaces.json", namespaces)
    dump_json(MAPS / "modules.json", modules_map)

    lines = [
        "# Q curation report",
        "",
        f"Generated by `tools/curate_q.py` from `tools/q_names.py` (hand-curated, source=file).",
        "",
        f"- Q declarations across all content variants: {len(decls)}",
        f"- Obfuscated-leaf declarations named: {sum(len(v) for v in by_leaf.values())} ({len(by_leaf)} distinct leaves)",
        f"- Readable-leaf declarations (name already in source): {len(readable_leaf_decls)}",
        f"- Missing names: {len(missing)}",
        f"- Full-name collisions: {len(collisions)}",
        f"- Contested leaves (name differs by namespace): {len(contested)}",
        f"- Namespace coverage missing: {ns_missing if ns_missing else 'none'}",
        f"- Module coverage missing: {mod_missing if mod_missing else 'none'}; extra: {mod_extra if mod_extra else 'none'}",
        "",
        "## Contested leaves",
        "",
    ]
    if contested:
        for leaf in sorted(contested):
            lines.append(f"- `{leaf}`: {contested[leaf]}")
    else:
        lines.append("- none")
    lines += ["", "## Anchor/curated conflicts kept (not overwritten)", ""]
    if anchor_conflicts:
        lines += [f"- {c}" for c in anchor_conflicts]
    else:
        lines.append("- none")
    if missing:
        lines += ["", "## Missing declarations", ""]
        lines += [f"- {d['module']} {d['relpath']}:{d['line_no']} {d['kind']} {d['full_name']}" for d in missing]
    if collisions:
        lines += ["", "## Collisions", ""]
        lines += [f"- `{k}` <= {collisions[k]}" for k in sorted(collisions)]
    (INDEX / "q_curation.md").write_text("\n".join(lines) + "\n")
    print(f"wrote maps (symbols {len(symbols)}, namespaces {len(namespaces)}, modules {len(modules_map)}); "
          f"contested={len(contested)} anchor_conflicts={len(anchor_conflicts)}")
    for c in anchor_conflicts:
        print(f"  kept: {c}")
    ok = not missing and not collisions and not ns_missing and not mod_missing and not mod_extra
    print("OK" if ok else "FAILED checks (see above / index/q_curation.md)")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
