#!/usr/bin/env python3
"""Harvest rfl ground-truth anchors from Statements/*Proved*.lean files.

An anchor is an equality  @<Readable.Full.Path> = @_root_.<obfuscated.path>
(430 of 431 occurrences drop exactly the leading statement-root component of
the readable path, so suffix alignment is used; see index/anchors_summary.md).

Outputs (merging into, never wholesale deleting, curated maps):
  index/anchors.json          every occurrence, with file + line
  index/anchors_summary.md    counts, conflicts, preserved leaves
  maps/namespaces.json        seeded prefix-path mappings (confidence exact unless contested)
  maps/symbols.json           seeded leaf mappings (confidence exact unless contested)
  index/repo.sqlite           anchors table refreshed (if the DB already exists)

Merge rule: pre-existing entries whose source is not 'anchor'/'seed' are kept
and reported as conflicts instead of being overwritten.
"""
from __future__ import annotations

import json
import re
import sqlite3
import sys
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ARITH = ROOT / "Arithmetic"
INDEX = ROOT / "index"
MAPS = ROOT / "maps"
DB_PATH = INDEX / "repo.sqlite"

PAIR_RE = re.compile(
    r"@?([A-Z][A-Za-z0-9_']*(?:\.[A-Za-z0-9_']+)+)\s*=\s*@?(?:_root_\.)?\(?([vw]\d{6}(?:\.[A-Za-z0-9_']+)+)\)?"
)
OBF_LEAF_RE = re.compile(r"[vw]\d{6}")


def load_json(path: Path) -> dict:
    if path.exists():
        return json.loads(path.read_text())
    return {}


def dump_json(path: Path, obj) -> None:
    path.write_text(json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False) + "\n")


def main() -> int:
    INDEX.mkdir(parents=True, exist_ok=True)
    MAPS.mkdir(parents=True, exist_ok=True)
    proved = sorted(ARITH.glob("*/src/Statements/*Proved*.lean"))
    occurrences = []
    for f in proved:
        project = f.relative_to(ARITH).parts[0]
        rel_to_src = f.relative_to(ARITH / project / "src")
        text = f.read_text()
        for m in PAIR_RE.finditer(text):
            readable, obf = m.group(1), m.group(2)
            line_no = text.count("\n", 0, m.start()) + 1
            rcomps, ocomps = readable.split("."), obf.split(".")
            # Drop the statement root when the readable path is one component
            # longer (the overwhelmingly common case); keep it otherwise.
            suffix = rcomps[1:] if len(rcomps) > len(ocomps) else rcomps
            occurrences.append(
                {
                    "readable": readable,
                    "readable_suffix": ".".join(suffix),
                    "obfuscated": obf,
                    "project": project,
                    "file": str(rel_to_src).replace("\\", "/"),
                    "line_no": line_no,
                }
            )
    print(f"anchor occurrences: {len(occurrences)} in {len(proved)} Proved files")

    # ---- aggregate mappings ----
    leaf_map: dict[str, set[str]] = defaultdict(set)          # obf leaf -> readable leaves (suffix-aligned)
    leaf_full_examples: dict[str, set[str]] = defaultdict(set)
    prefix_map: dict[str, set[str]] = defaultdict(set)        # obf prefix path -> readable prefix path
    prefix_examples: dict[str, set[str]] = defaultdict(set)
    full_map: dict[str, set[str]] = defaultdict(set)          # obf full -> readable suffix full
    root_counts: Counter = Counter()
    preserved: dict[str, set[str]] = defaultdict(set)         # non-obf leaf -> readable leaves
    comp_ns: dict[str, set[str]] = defaultdict(set)           # obf component in namespace position -> readable names
    lengths: Counter = Counter()
    for occ in occurrences:
        rcomps = occ["readable_suffix"].split(".")
        ocomps = occ["obfuscated"].split(".")
        lengths[len(occ["readable"].split(".")) - len(ocomps)] += 1
        root_counts[ocomps[0]] += 1
        full_map[occ["obfuscated"]].add(occ["readable_suffix"])
        aligned = min(len(rcomps), len(ocomps))
        for i in range(1, aligned + 1):
            oc, rc = ocomps[-i], rcomps[-i]
            if i > 1:
                # proper namespace prefixes only (i == 1 would be the full symbol path)
                obf_prefix = ".".join(ocomps[: len(ocomps) - i + 1])
                read_prefix = ".".join(rcomps[: len(rcomps) - i + 1])
                prefix_map[obf_prefix].add(read_prefix)
                prefix_examples[obf_prefix].add(f"{occ['readable']} = {occ['obfuscated']}")
                if OBF_LEAF_RE.fullmatch(oc):
                    comp_ns[oc].add(rc)
            if i == 1:
                if OBF_LEAF_RE.fullmatch(oc):
                    leaf_map[oc].add(rc)
                    leaf_full_examples[oc].add(f"{occ['readable']} = {occ['obfuscated']}")
                else:
                    preserved[oc].add(rc)

    leaf_conflicts = {k: sorted(v) for k, v in leaf_map.items() if len(v) > 1}
    # Role conflicts: same id is a different readable name in namespace position vs leaf position.
    role_conflicts = {
        k: {"leaf": sorted(v), "namespace": sorted(comp_ns[k])}
        for k, v in leaf_map.items()
        if comp_ns.get(k) and set(comp_ns[k]) != set(v)
    }
    prefix_conflicts = {k: sorted(v) for k, v in prefix_map.items() if len(v) > 1}
    full_conflicts = {k: sorted(v) for k, v in full_map.items() if len(v) > 1}
    print(f"leaf conflicts: {leaf_conflicts}")
    print(f"role conflicts (leaf vs namespace name): {role_conflicts}")
    print(f"prefix conflicts: {len(prefix_conflicts)} {sorted(prefix_conflicts)[:10]}")
    print(f"full-path conflicts (after dropping statement root): {len(full_conflicts)}")

    # ---- optional declaration lookup for kinds ----
    kind_by_full: dict[str, str] = {}
    decl_modules_by_full: dict[str, set[str]] = defaultdict(set)
    if DB_PATH.exists():
        con = sqlite3.connect(DB_PATH)
        try:
            for full, kind, mod in con.execute(
                "SELECT full_name, kind, defined_in_module FROM declarations"
            ):
                kind_by_full.setdefault(full, kind)
                decl_modules_by_full[full].add(mod)
        except sqlite3.Error as e:
            print(f"warning: sqlite lookup failed: {e}", file=sys.stderr)
        con.close()
    else:
        print("warning: index/repo.sqlite not found; symbol kinds left unset (run build_index.py first)")

    # ---- seed namespaces.json ----
    namespaces = load_json(MAPS / "namespaces.json")
    # Drop stale anchor-sourced keys no longer produced (curated entries survive).
    namespaces = {
        k: v for k, v in namespaces.items()
        if not (isinstance(v, dict) and v.get("source") == "anchor" and k not in prefix_map)
    }
    kept_conflicts = []
    for obf_prefix in sorted(prefix_map):
        readable_options = sorted(prefix_map[obf_prefix])
        existing = namespaces.get(obf_prefix)
        if existing and existing.get("source") not in ("anchor", "seed", None):
            kept_conflicts.append(f"namespaces {obf_prefix}: kept curated {existing.get('name')!r} over anchor {readable_options}")
            continue
        examples = sorted(prefix_examples[obf_prefix])
        entry = {
            "name": readable_options[0] if len(readable_options) == 1 else readable_options,
            "confidence": "exact" if len(readable_options) == 1 else "medium",
            "source": "anchor",
            "notes": f"Suffix-aligned anchor prefix; e.g. {examples[0]}"
            + (f"; contested alternatives: {readable_options[1:]}" if len(readable_options) > 1 else ""),
        }
        if len(readable_options) > 1:
            entry["alternatives"] = readable_options
        namespaces[obf_prefix] = entry

    # ---- seed symbols.json ----
    symbols = load_json(MAPS / "symbols.json")
    symbols = {
        k: v for k, v in symbols.items()
        if not (isinstance(v, dict) and v.get("source") == "anchor" and k not in leaf_map)
    }
    # primary namespace + kinds per leaf from anchors/DB
    leaf_namespaces: dict[str, Counter] = defaultdict(Counter)
    leaf_kinds: dict[str, Counter] = defaultdict(Counter)
    leaf_modules: dict[str, set[str]] = defaultdict(set)
    for occ in occurrences:
        ocomps = occ["obfuscated"].split(".")
        leaf = ocomps[-1]
        if not OBF_LEAF_RE.fullmatch(leaf):
            continue
        leaf_namespaces[leaf][".".join(ocomps[:-1])] += 1
        if occ["obfuscated"] in kind_by_full:
            leaf_kinds[leaf][kind_by_full[occ["obfuscated"]]] += 1
        leaf_modules[leaf] |= decl_modules_by_full.get(occ["obfuscated"], set())
    for leaf in sorted(leaf_map):
        existing = symbols.get(leaf)
        if existing and existing.get("source") not in ("anchor", "seed", None):
            kept_conflicts.append(f"symbols {leaf}: kept curated {existing.get('name')!r} over anchor {sorted(leaf_map[leaf])}")
            continue
        options = sorted(leaf_map[leaf])
        role = role_conflicts.get(leaf)
        ns_counter = leaf_namespaces.get(leaf, Counter())
        primary_ns = ns_counter.most_common(1)[0][0] if ns_counter else ""
        kind_counter = leaf_kinds.get(leaf, Counter())
        entry = {
            "name": options[0] if len(options) == 1 else options,
            "kind": kind_counter.most_common(1)[0][0] if kind_counter else None,
            "namespace": primary_ns,
            "namespaces": sorted(ns_counter),
            "defined_in": sorted(leaf_modules.get(leaf, set()))[:1],
            "confidence": "exact" if len(options) == 1 and not role else "medium",
            "source": "anchor",
            "notes": "Leaf mapping from rfl anchors; leaf ids are reused across namespaces, "
            "so `namespaces` lists every anchored enclosing namespace and `namespace` is the most frequent. "
            f"e.g. {sorted(leaf_full_examples[leaf])[0]}"
            + (
                f" ROLE-CONTESTED: as a namespace component this id is {role['namespace']}, "
                "as a leaf it is the name(s) above; path-keyed mappings in namespaces.json/anchors.json disambiguate."
                if role else ""
            ),
        }
        alternatives = list(options)
        if role:
            alternatives += [f"namespace:{x}" for x in role["namespace"] if x not in options]
        if len(alternatives) > 1:
            entry["alternatives"] = alternatives
        symbols[leaf] = entry

    # modules.json: ensure exists (filled in Phase 2+)
    modules_path = MAPS / "modules.json"
    modules = load_json(modules_path)
    dump_json(modules_path, modules)

    dump_json(MAPS / "namespaces.json", namespaces)
    dump_json(MAPS / "symbols.json", symbols)
    dump_json(INDEX / "anchors.json", occurrences)

    # ---- refresh sqlite anchors table ----
    if DB_PATH.exists():
        con = sqlite3.connect(DB_PATH)
        con.execute("DROP TABLE IF EXISTS anchors")
        con.execute(
            "CREATE TABLE anchors(readable TEXT, readable_suffix TEXT, obfuscated TEXT, "
            "project TEXT, file TEXT, line_no INTEGER)"
        )
        con.executemany(
            "INSERT INTO anchors VALUES (?,?,?,?,?,?)",
            [(o["readable"], o["readable_suffix"], o["obfuscated"], o["project"], o["file"], o["line_no"]) for o in occurrences],
        )
        con.commit()
        con.close()

    # ---- summary report ----
    uniq = {(o["readable_suffix"], o["obfuscated"]) for o in occurrences}
    lines = [
        "# Anchor summary",
        "",
        f"- Proved files: {len(proved)}",
        f"- Anchor occurrences: {len(occurrences)} ({len(uniq)} unique (readable-suffix, obfuscated) pairs)",
        f"- Readable-minus-obfuscated component count: {dict(sorted(lengths.items()))}",
        f"- Obfuscated roots: {root_counts.most_common()}",
        f"- Leaf mappings seeded: {len(leaf_map)}; contested leaves: {len(leaf_conflicts)}",
        f"- Prefix-path mappings seeded: {len(prefix_map)}; contested prefixes: {len(prefix_conflicts)}",
        f"- Full-path conflicts after dropping statement root: {len(full_conflicts)}",
        "",
        "## Contested leaves (same obfuscated leaf, different readable leaves)",
        "",
    ]
    if leaf_conflicts:
        for k in sorted(leaf_conflicts):
            lines.append(f"- `{k}` → {leaf_conflicts[k]} (examples: {sorted(leaf_full_examples[k])[:4]})")
    else:
        lines.append("- none")
    lines += ["", "## Contested prefixes", ""]
    if prefix_conflicts:
        for k in sorted(prefix_conflicts):
            lines.append(f"- `{k}` → {prefix_conflicts[k]}")
    else:
        lines.append("- none")
    lines += ["", "## Role-contested ids (leaf name differs from namespace-component name)", ""]
    if role_conflicts:
        for k in sorted(role_conflicts):
            lines.append(f"- `{k}`: leaf {role_conflicts[k]['leaf']}, namespace component {role_conflicts[k]['namespace']}")
    else:
        lines.append("- none")
    lines += ["", "## Preserved (non-obfuscated) leaves in anchors", ""]
    for k in sorted(preserved):
        lines.append(f"- `{k}` → {sorted(preserved[k])}")
    lines += ["", "## Interpretation", "",
              "Suffix alignment (dropping the leading statement-root component) is exact for every",
              "occurrence except `ExtendedRiemannHypothesis.Statement = w920300.w740790`, where the",
              "lengths are equal and the root component itself aligns. Full obfuscated paths map to a",
              "unique readable suffix in all cases after that drop except `w439130.w330191`",
              "(`Arithmetic.cRel` vs `Arithmetic.kappa1`). Leaf ids are reused across",
              "namespaces (e.g. `w186652` = `Ground` under two different parents). One leaf is contested",
              "as a leaf (`w330191`: `cRel` vs `kappa1`), and two ids are role-contested (`v992012`: leaf",
              "`Bounded` vs namespace `BoundedDegree`; `v819083`: leaf `Points` vs namespace `PointBounds`):",
              "full-path mappings remain exact even where the bare leaf/component is contested, so",
              "path-keyed `maps/namespaces.json` entries are authoritative over leaf-keyed",
              "`maps/symbols.json` entries for those ids, and a future renamer must disambiguate them by",
              "full path / position, not by leaf alone.",
              ]
    if kept_conflicts:
        lines += ["", "## Kept curated entries (not overwritten)", ""]
        lines += [f"- {c}" for c in kept_conflicts]
    (INDEX / "anchors_summary.md").write_text("\n".join(lines) + "\n")
    print(f"wrote maps/namespaces.json ({len(namespaces)}), maps/symbols.json ({len(symbols)}), index/anchors.json")
    for c in kept_conflicts:
        print(f"  kept: {c}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
