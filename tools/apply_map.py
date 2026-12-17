#!/usr/bin/env python3
"""Deterministic, token-aware Lean de-obfuscator for this repository.

Materializes deobf/<project>/ from Arithmetic/<project>/ (never modified) plus
maps/{namespaces,symbols,modules}.json, following DEOBF_PLAN.md Phase 5.

Renaming rules (full discussion in docs/method-and-scope.md):

* Token-aware lexing: comments (--, nested /- -/), strings ("...", r"...",
  r#"..."#), char literals and «quoted» identifiers are never touched; only
  identifier tokens in code are rewritten, never substrings.
* Paths are resolved COMPONENTWISE, left to right.  At each step the obfuscated
  prefix accumulated so far is looked up: first as a namespace
  (maps/namespaces.json, longest match wins because the walk consumes
  components), then as a declaration (maps/symbols.json full-name entry,
  including the q_/core_/p12_alternatives dictionaries; the index must also
  contain the declaration).  A token is rewritten only if its LAST component
  resolves - partial paths are left unchanged (fail closed).
* Lean name resolution order is reproduced: the enclosing namespace is tried
  first, then each active `open` namespace, then the root.  `_root_.` forces
  the root.  Structure fields are not declarations in the index, so field
  projections are never renamed.
* Bare leaves only rename when exactly one candidate resolves to one readable
  name; a leaf that also occurs in a binder position (possible local) or whose
  readable name already occurs in the file (capture risk) is skipped and
  logged.
* `import [PQR].Mxxxxx` (and public/private import) is rewritten through
  maps/modules.json; the file is written under the readable path.

Outputs: src/ tree (readable module paths), lakefile.toml (globs updated),
lean-toolchain and lake-manifest.json copied, reverse_map.json (readable ->
original obfuscated name), stats.json.  --file/--stdout previews one file.

Exit status is nonzero on scope/path collisions or mapping errors.
"""
from __future__ import annotations

import argparse
import json
import re
import shutil
import sqlite3
import sys
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ARITH = ROOT / "Arithmetic"
INDEX = ROOT / "index"
MAPS = ROOT / "maps"
DEOBF = ROOT / "deobf"
DB_PATH = INDEX / "repo.sqlite"

OBF_COMP = re.compile(r"^[vw]\d{6}$")
MODULE_OBF = re.compile(r"^[PQR]\.M\d{5}$")
IDENT_START = re.compile(r"[A-Za-z_\u00C0-\u02AF\u0370-\u1FFF\u2100-\uFFFF]")
IDENT_CONT = re.compile(r"[A-Za-z0-9'!?\u00C0-\u02AF\u0370-\u1FFF\u2100-\uFFFF_]")
DECL_KEYWORDS = {"theorem", "lemma", "def", "abbrev", "structure", "class", "inductive", "instance"}
BINDER_KEYWORDS = {"intro", "rintro", "obtain", "have", "let", "fun", "match", "with", "case", "rcases", "choose", "refine"}


# --------------------------------------------------------------------------
# lexing
# --------------------------------------------------------------------------
def lex_lean(text: str):
    """Split text into code / non-code segments: [(is_code, start, end)]."""
    segs = []
    i, n = 0, len(text)
    code_start = 0

    def flush(upto):
        nonlocal code_start
        if upto > code_start:
            segs.append((True, code_start, upto))

    while i < n:
        c = text[i]
        two = text[i:i + 2]
        if two == "--":
            flush(i)
            j = text.find("\n", i)
            j = n if j < 0 else j
            segs.append((False, i, j))
            i = code_start = j
        elif two == "/-":
            flush(i)
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith("/-", j):
                    depth += 1
                    j += 2
                elif text.startswith("-/", j):
                    depth -= 1
                    j += 2
                else:
                    j += 1
            segs.append((False, i, j))
            i = code_start = j
        elif c == "r" and i + 1 < n and text[i + 1] in '#"':
            k = i + 1
            hashes = 0
            while k < n and text[k] == "#":
                hashes += 1
                k += 1
            if k < n and text[k] == '"':
                flush(i)
                close = '"' + "#" * hashes
                j = text.find(close, k + 1)
                j = n if j < 0 else j + len(close)
                segs.append((False, i, j))
                i = code_start = j
            else:
                i += 1
        elif c == '"':
            flush(i)
            j = i + 1
            while j < n:
                if text[j] == "\\":
                    j += 2
                elif text[j] == '"':
                    j += 1
                    break
                else:
                    j += 1
            segs.append((False, i, j))
            i = code_start = j
        elif c == "'" and (i == 0 or not IDENT_CONT.match(text[i - 1])):
            flush(i)
            j = i + 1
            if j < n and text[j] == "\\":
                j += 3
            else:
                j += 1
            if j < n and text[j] == "'":
                j += 1
            segs.append((False, i, j))
            i = code_start = j
        elif c == "«":
            j = text.find("»", i)
            i = n if j < 0 else j + 1
        else:
            i += 1
    flush(n)
    return segs


def ident_tokens(text: str, code_segs):
    """Yield (start, end, components) for dotted identifier tokens in code."""
    for _is_code, a, b in code_segs:
        i = a
        while i < b:
            c = text[i]
            if c == "_" or IDENT_START.match(c) or c == "«":
                start = i
                comps = []
                while True:
                    if i < b and text[i] == "«":
                        j = text.find("»", i)
                        if j < 0 or j >= b:
                            break
                        comps.append(text[i:j + 1])
                        i = j + 1
                    else:
                        j = i
                        while j < b and (IDENT_CONT.match(text[j]) or text[j] == "«"):
                            if text[j] == "«":
                                k = text.find("»", j)
                                j = b if k < 0 else k + 1
                            else:
                                j += 1
                        if j == i:
                            break
                        comps.append(text[i:j])
                        i = j
                    if i + 1 < b and text[i] == "." and (IDENT_START.match(text[i + 1]) or text[i + 1] in "_«"):
                        i += 1
                        continue
                    break
                if comps:
                    yield start, i, comps
                if i == start:
                    i += 1
            elif c.isdigit():
                j = i
                while j < b and (text[j].isdigit() or (text[j] == "." and j + 1 < b and text[j + 1].isdigit())):
                    j += 1
                i = j
            else:
                i += 1


# --------------------------------------------------------------------------
# maps
# --------------------------------------------------------------------------
class Maps:
    def __init__(self):
        self.ns = json.loads((MAPS / "namespaces.json").read_text())
        self.sym = json.loads((MAPS / "symbols.json").read_text())
        self.mod = json.loads((MAPS / "modules.json").read_text())

        self.ns_map = {k: v["name"] for k, v in self.ns.items() if isinstance(v.get("name"), str)}
        self.sym_map: dict[str, str] = {}
        self.sym_ambig: set[str] = set()
        for leaf, e in self.sym.items():
            names = e.get("namespaces") or ([e["namespace"]] if e.get("namespace") else [])
            name = e.get("name")
            alts = e.get("alternatives")
            for ns in names:
                full = f"{ns}.{leaf}"
                if isinstance(name, str):
                    self.sym_map[full] = name
                else:
                    self.sym_ambig.add(full)
                if alts and len({a for a in alts if not str(a).startswith("namespace:")}) > 1:
                    self.sym_ambig.add(full)
            for field in ("q_alternatives", "core_alternatives", "p12_alternatives"):
                for full, alt in (e.get(field) or {}).items():
                    if isinstance(alt, str):
                        self.sym_map[full] = alt
                        self.sym_ambig.discard(full)
        self.mod_map = {k: v["path"] for k, v in self.mod.items() if isinstance(v.get("path"), str)}
        rev = defaultdict(list)
        for k, v in self.mod_map.items():
            rev[v].append(k)
        self.mod_collisions = {k: v for k, v in rev.items() if len(v) > 1}
        self.readable_decls: set[str] = set()
        self.readable_ns: set[str] = set()
        for v in self.ns_map.values():
            parts = v.split(".")
            for i in range(1, len(parts) + 1):
                self.readable_ns.add(".".join(parts[:i]))


def load_decl_names() -> set[str]:
    if not DB_PATH.exists():
        print("error: index/repo.sqlite missing; run tools/build_index.py first", file=sys.stderr)
        sys.exit(1)
    con = sqlite3.connect(DB_PATH)
    names = {r[0] for r in con.execute("SELECT DISTINCT full_name FROM declarations")}
    con.close()
    return names


# --------------------------------------------------------------------------
# per-file renaming
# --------------------------------------------------------------------------
class FileRenamer:
    def __init__(self, text: str, relpath: str, maps: Maps, decl_names: set[str]):
        self.text = text
        self.relpath = relpath
        self.maps = maps
        self.decl_names = decl_names
        self.repls: list[tuple[int, int, str, str, str]] = []
        self.log: list[dict] = []
        # (kind, full obf name, opens)
        self.ns_stack: list[tuple[str, str, list[str]]] = [("root", "", [])]
        self.binder_names = self._binder_names() | self._field_names()
        self.bare_occ: dict[str, list[dict]] = defaultdict(list)

    # -- state -------------------------------------------------------------
    def enclosing_ns(self) -> str:
        for k, n, _ in reversed(self.ns_stack):
            if k == "namespace" and n:
                return n
        return ""

    def active_opens(self) -> list[str]:
        out = []
        for _k, _n, opens in self.ns_stack:
            out.extend(opens)
        return out

    def _binder_names(self) -> set[str]:
        names = set()
        # after binder keywords
        for m in re.finditer(r"\b(?:" + "|".join(BINDER_KEYWORDS) + r")\b[\s(]*([A-Za-z_][A-Za-z0-9_'!?]*)", self.text):
            names.add(m.group(1))
        # bracketed binders `(x : T)`, `{x : T}`, `[x : T]`, `⟨x : T⟩`
        for m in re.finditer(r"[(\[{⟨]\s*([A-Za-z_][A-Za-z0-9_'!?]*)\s*:", self.text):
            names.add(m.group(1))
        # quantified variables
        for m in re.finditer(r"[∀∃]\s*([A-Za-z_][A-Za-z0-9_'!?]*)", self.text):
            names.add(m.group(1))
        # match patterns `| name ...`
        for m in re.finditer(r"(?:^\s*|\n\s*)\|\s*([A-Za-z_][A-Za-z0-9_'!?]*)", self.text):
            names.add(m.group(1))
        # `variable` lines: identifiers in binder position inside brackets
        for m in re.finditer(r"\bvariable\b[^\n]*", self.text):
            line = m.group(0)
            for grp in re.finditer(r"[\(\{\[]([^)\]}]*)", line):
                before_colon = grp.group(1).split(":")[0]
                names.update(re.findall(r"[A-Za-z_][A-Za-z0-9_'!?]*", before_colon))
        return names

    def _field_names(self) -> set[str]:
        """Field names declared inside structure/class/inductive bodies."""
        fields: set[str] = set()
        in_struct = False
        for line in self.text.splitlines():
            m = re.match(r"^[ \t]*(?:@\[[^\]\n]*\][ \t]*)?(?:(?:public|private|protected|noncomputable|partial|unsafe|irreducible)[ \t]+)*"
                         r"(structure|class|inductive|def|theorem|lemma|abbrev|instance|namespace|section|end)\b", line)
            if m:
                in_struct = m.group(1) in ("structure", "class", "inductive")
                if in_struct and "where" in line:
                    line = line.split("where", 1)[1]
                else:
                    continue
            if not in_struct:
                continue
            t = line.strip().lstrip("[{(⟨ ")
            mm = re.match(r"([A-Za-z_][A-Za-z0-9_'!?]*(?:[ \t]+[A-Za-z_][A-Za-z0-9_'!?]*)*)[ \t]*:", t)
            if mm:
                fields.update(mm.group(1).split())
        return fields

    def token_occurs(self, name: str) -> bool:
        return re.search(r"(?<![A-Za-z0-9_'])" + re.escape(name) + r"(?![A-Za-z0-9_'])", self.text) is not None

    # -- path walk ---------------------------------------------------------
    def _walk(self, base: list[str], require: str = "any"):
        """Resolve components left to right.

        Returns (readable_components, ok).  ok iff the last component resolved
        (as a declaration when require == 'decl', as a namespace when
        require == 'ns', either otherwise).
        """
        out: list[str] = []
        cur: list[str] = []
        ok = False
        for idx, comp in enumerate(base):
            cur.append(comp)
            key = ".".join(cur)
            is_last = idx == len(base) - 1
            ns = self.maps.ns_map.get(key)
            decl = None
            if key in self.decl_names and key not in self.maps.sym_ambig:
                decl = self.maps.sym_map.get(key)
            if ns is not None and (not is_last or decl is None or require == "ns"):
                out = ns.split(".")
                ok = is_last
            elif decl is not None and (not is_last or require in ("decl", "any")):
                out = out + [decl]
                ok = is_last
            else:
                out = out + [comp]
                ok = False
        return out, ok

    def _resolve_token(self, comps: list[str], require: str = "any"):
        """Readable replacement components for a (possibly _root_-prefixed) path."""
        root = comps[0] == "_root_"
        rest = comps[1:] if root else comps
        if not rest:
            return None
        if root:
            out, ok = self._walk(rest, require=require)
            return (["_root_"] + out) if ok else None
        for anc in self._ancestors():
            out, ok = self._walk(anc.split(".") + rest, require=require)
            if not ok:
                continue
            anc_read, anc_ok = self._walk(anc.split("."), require="ns")
            if anc_ok and out[:len(anc_read)] == anc_read and len(out) > len(anc_read):
                return out[len(anc_read):]
        out, ok = self._walk(rest, require=require)
        return out if ok else None

    def _ancestors(self) -> list[str]:
        """Enclosing namespace and its proper ancestors, deepest first."""
        ns = self.enclosing_ns()
        if not ns:
            return []
        parts = ns.split(".")
        return [".".join(parts[:i]) for i in range(len(parts), 0, -1)]

    def _resolved_obf(self, comps: list[str]) -> str:
        """The absolute obfuscated path a namespace/open header denotes."""
        if comps and comps[0] == "_root_":
            return ".".join(comps[1:])
        for anc in self._ancestors():
            base = anc.split(".") + comps
            _out, ok = self._walk(base, require="ns")
            if ok:
                return ".".join(base)
        return ".".join(comps)

    # -- emission ----------------------------------------------------------
    def _emit(self, start, end, comps, require, reason):
        new = self._resolve_token(comps, require=require)
        if new is None:
            return
        old = ".".join(comps)
        new_s = ".".join(new)
        if new_s != old:
            self.repls.append((start, end, old, new_s, reason))

    def _emit_import(self, comps, start, end):
        mod = ".".join(comps)
        if MODULE_OBF.match(mod) and mod in self.maps.mod_map:
            self.repls.append((start, end, mod, self.maps.mod_map[mod], "import"))

    def _resolve_bare(self, leaf: str):
        """All readable names for a bare leaf under Lean's resolution order."""
        found = []
        seen_anc = set()
        for anc in self._ancestors():
            out, ok = self._walk(anc.split(".") + [leaf], require="decl")
            if not ok:
                continue
            nm = ".".join(out)
            if nm not in seen_anc:
                seen_anc.add(nm)
                found.append((f"ns:{anc}", nm))
        for o in self.active_opens():
            out, ok = self._walk(o.split(".") + [leaf], require="decl")
            if ok:
                found.append((f"open:{o}", ".".join(out)))
        out, ok = self._walk([leaf], require="decl")
        if ok:
            found.append(("root", ".".join(out)))
        return found

    # -- main pass ---------------------------------------------------------
    def run(self) -> str:
        text = self.text
        segs = lex_lean(text)
        tokens = list(ident_tokens(text, segs))
        line_starts = [0] + [m.end() for m in re.finditer("\n", text)]
        cmd_re = re.compile(
            r"^[ \t]*(?:@\[[^\]\n]*\][ \t]*)?"
            r"(?:(?:public|private|protected|noncomputable|partial|unsafe|irreducible)[ \t]+)*"
            r"(import|namespace|section|end|open|" + "|".join(sorted(DECL_KEYWORDS)) + r")\b[ \t]*", re.M)
        line_cmd = {}
        for li, s in enumerate(line_starts):
            m = cmd_re.match(text, s)
            if m:
                end = text.find("\n", s)
                line_cmd[li] = (m.group(1), m.end(), len(text) if end < 0 else end)

        def line_of(pos):
            lo, hi = 0, len(line_starts)
            while lo + 1 < hi:
                mid = (lo + hi) // 2
                if line_starts[mid] <= pos:
                    lo = mid
                else:
                    hi = mid
            return lo

        # scope events (namespace/section/end/open) in token order
        events = []
        for start, end, comps in tokens:
            cmd = line_cmd.get(line_of(start))
            if cmd and cmd[1] <= start < cmd[2] and cmd[0] in ("namespace", "section", "end", "open"):
                events.append((cmd[0], comps, start, end))
        events.sort(key=lambda e: e[2])

        ev_i = 0
        claimed_lines: set[int] = set()
        for start, end, comps in tokens:
            while ev_i < len(events) and events[ev_i][2] <= start:
                kind, ecomps, s0, e0 = events[ev_i]
                ev_i += 1
                if kind == "namespace":
                    full = self._resolved_obf(ecomps)
                    self.ns_stack.append(("namespace", full, []))
                    self._emit(s0, e0, ecomps, "ns", "namespace")
                elif kind == "section":
                    self.ns_stack.append(("section", "", []))
                elif kind == "end":
                    if ecomps:
                        full = self._resolved_obf(ecomps)
                        hit = None
                        for i in range(len(self.ns_stack) - 1, 0, -1):
                            nm = self.ns_stack[i][1]
                            if nm == full or nm.endswith("." + ".".join(ecomps)) or nm == ".".join(ecomps):
                                hit = i
                                break
                        if hit is not None:
                            self.ns_stack = self.ns_stack[:hit]
                        elif len(self.ns_stack) > 1:
                            self.ns_stack.pop()
                        self._emit(s0, e0, ecomps, "ns", "end")
                    elif len(self.ns_stack) > 1:
                        self.ns_stack.pop()
                elif kind == "open":
                    full = self._resolved_obf(ecomps)
                    self.ns_stack[-1][2].append(full)
                    self._emit(s0, e0, ecomps, "ns", "open")

            cmd = line_cmd.get(line_of(start))
            if cmd:
                kw, kw_end, line_end = cmd
                if kw_end <= start < line_end:
                    if kw == "import":
                        if line_of(start) not in claimed_lines:
                            claimed_lines.add(line_of(start))
                            self._emit_import(comps, start, end)
                            continue
                    elif kw in ("namespace", "end", "open", "section"):
                        continue
                    elif kw in DECL_KEYWORDS and line_of(start) not in claimed_lines:
                        claimed_lines.add(line_of(start))
                        self._emit(start, end, comps, "decl", "decl")
                        continue
            self._emit_reference(comps, start, end)
        file_names = {c for _s, _e, comps in tokens for c in comps}
        self._finish_bare(file_names)
        return self.apply()

    def _emit_reference(self, comps: list[str], start: int, end: int):
        if len(comps) > 1:
            self._emit(start, end, comps, "decl", "qualified")
            return
        leaf = comps[0]
        if not OBF_COMP.match(leaf):
            return
        if start > 0 and self.text[start - 1] == ".":
            return  # field projection / dot notation
        if leaf in self.binder_names:
            self.bare_occ[leaf].append({"start": start, "end": end, "full": None})
            return
        found = self._resolve_bare(leaf)
        names = {full for _, full in found}
        occ = {"start": start, "end": end, "full": None, "repl": None}
        if len(names) == 1:
            full = names.pop()
            occ["full"] = full
            short = full.rsplit(".", 1)[-1]
            if self._no_capture(full, short):
                occ["repl"] = short
            elif self._resolves_to(full):
                occ["repl"] = full  # qualify to dodge capture
        self.bare_occ[leaf].append(occ)

    def _resolves_to(self, readable_full: str) -> bool:
        """Would the readable dotted path resolve to itself from this scope?"""
        comps = readable_full.split(".")
        ns = self.enclosing_ns()
        if ns:
            nsr, ok = self._walk(ns.split("."), require="ns")
            if ok:
                parts = nsr
                for i in range(len(parts), 0, -1):
                    cand = ".".join(parts[:i] + [comps[0]])
                    if cand in self.maps.readable_ns or cand in self.maps.readable_decls:
                        return cand == comps[0]
        for o in self.active_opens():
            orr, ok = self._walk(o.split("."), require="ns")
            if ok:
                cand = ".".join(orr + [comps[0]])
                if cand in self.maps.readable_ns or cand in self.maps.readable_decls:
                    return cand == comps[0]
        return True

    def _no_capture(self, intended_full: str, leaf: str) -> bool:
        """Does `leaf` still resolve to intended_full after renaming?"""
        ns = self.enclosing_ns()
        if ns:
            nsr, ok = self._walk(ns.split("."), require="ns")
            if ok:
                parts = nsr
                for i in range(len(parts), 0, -1):
                    cand = ".".join(parts[:i] + [leaf])
                    if cand in self.maps.readable_decls:
                        return cand == intended_full
        for o in self.active_opens():
            orr, ok = self._walk(o.split("."), require="ns")
            if ok:
                cand = ".".join(orr + [leaf])
                if cand in self.maps.readable_decls:
                    return cand == intended_full
        return leaf not in self.maps.readable_decls or leaf == intended_full

    def _finish_bare(self, file_names: set[str]):
        """Rename a bare leaf consistently across the file, or fail closed."""
        proposals = {}
        for leaf, occ in self.bare_occ.items():
            fulls = {o["full"] for o in occ}
            if None in fulls:
                self.log.append({"kind": "bare-local-or-unresolved-skip", "token": leaf,
                                 "occurrences": len(occ)})
                continue
            if len(fulls) != 1:
                self.log.append({"kind": "bare-ambiguous-skip", "token": leaf,
                                 "candidates": sorted(fulls)[:6], "occurrences": len(occ)})
                continue
            if any(o["repl"] is None for o in occ):
                self.log.append({"kind": "bare-capture-skip", "token": leaf,
                                 "target": next(iter(fulls)), "occurrences": len(occ)})
                continue
            name = next(iter(fulls)).rsplit(".", 1)[-1]
            if name == leaf:
                continue
            if name in file_names:
                self.log.append({"kind": "bare-capture-skip", "token": leaf, "target": name,
                                 "occurrences": len(occ)})
                continue
            proposals[leaf] = name
        by_name = defaultdict(list)
        for leaf, name in proposals.items():
            by_name[name].append(leaf)
        for leaf, name in sorted(proposals.items()):
            if len(by_name[name]) > 1:
                self.log.append({"kind": "bare-ambiguous-skip", "token": leaf,
                                 "candidates": [f"shared:{name}"], "occurrences": len(self.bare_occ[leaf])})
                continue
            for o in self.bare_occ[leaf]:
                self.repls.append((o["start"], o["end"], leaf, o["repl"], "bare"))

    def apply(self) -> str:
        seen = {}
        for r in self.repls:
            seen.setdefault((r[0], r[1]), r)
        final = sorted(seen.values())
        out, pos = [], 0
        for start, end, old, new, _reason in final:
            if start < pos:
                continue
            out.append(self.text[pos:start])
            out.append(new)
            pos = end
        out.append(self.text[pos:])
        return "".join(out)

    def renames(self):
        seen = {}
        for r in self.repls:
            seen[(r[0], r[1])] = r
        return [r for r in sorted(seen.values())]


# --------------------------------------------------------------------------
# project driver
# --------------------------------------------------------------------------
def audit_scopes(maps: Maps, decl_names: set[str]) -> dict[str, list[str]]:
    """Two distinct obfuscated declarations resolving to one readable full name."""
    fr = FileRenamer("", "", maps, decl_names)
    con = sqlite3.connect(DB_PATH)
    rev: dict[str, set[str]] = defaultdict(set)
    for (full,) in con.execute("SELECT DISTINCT full_name FROM declarations"):
        leaf = full.split(".")[-1]
        if leaf not in maps.sym:
            continue
        out, ok = fr._walk(full.split("."), require="decl")
        if ok:
            rev[".".join(out)].add(full)
    con.close()
    maps.readable_decls = set(rev)
    return {k: sorted(v) for k, v in rev.items() if len(v) > 1}


def update_lakefile(text: str) -> str:
    # files renamed to Core./Corollaries./Arithmetic. roots keep the P lean_lib
    # options (autoImplicit = false).
    return re.sub(r'globs = \["P\.\+"\]',
                  'globs = ["P.+", "Core.+", "Corollaries.+", "Arithmetic.+"]', text)


def process_project(project: str) -> int:
    src = ARITH / project / "src"
    out_root = DEOBF / project
    if not src.is_dir():
        print(f"error: {src} not found", file=sys.stderr)
        return 1
    maps = Maps()
    if maps.mod_collisions:
        print(f"error: module path collisions in maps/modules.json: {maps.mod_collisions}", file=sys.stderr)
        return 1
    decl_names = load_decl_names()
    collisions_scope = audit_scopes(maps, decl_names)
    if collisions_scope:
        print(f"error: scope collisions (distinct declarations, same readable name): {collisions_scope}", file=sys.stderr)
        return 1

    files = sorted(src.rglob("*.lean"))
    out_files = {}
    for f in files:
        rel = str(f.relative_to(src)).replace("\\", "/")
        module = rel[:-5].replace("/", ".")
        out_files[module] = (maps.mod_map[module].replace(".", "/") + ".lean") if module in maps.mod_map else rel
    rev = defaultdict(list)
    for m, r in out_files.items():
        rev[r].append(m)
    path_collisions = {k: v for k, v in rev.items() if len(v) > 1}
    if path_collisions:
        print(f"error: output path collisions: {path_collisions}", file=sys.stderr)
        return 1

    if out_root.exists():
        shutil.rmtree(out_root)
    stats = Counter()
    reverse = {"modules": {}, "namespaces": {}, "symbols": {}}
    skipped = []
    for f in files:
        rel = str(f.relative_to(src)).replace("\\", "/")
        module = rel[:-5].replace("/", ".")
        dst = out_root / "src" / out_files[module]
        dst.parent.mkdir(parents=True, exist_ok=True)
        fr = FileRenamer(f.read_text(errors="replace"), rel, maps, decl_names)
        dst.write_text(fr.run())
        stats["files"] += 1
        for _s, _e, old, new, reason in fr.renames():
            stats[f"renamed_{reason}"] += 1
            if reason == "import":
                reverse["modules"][new] = old
            elif reason in ("namespace", "end", "open"):
                reverse["namespaces"][new] = old
            else:
                reverse["symbols"][new] = old
        stats["ambiguous_skipped"] += sum(1 for l in fr.log if "skip" in l["kind"])
        skipped.extend({"file": rel, **l} for l in fr.log)

    for name in ("lean-toolchain", "lake-manifest.json"):
        if (ARITH / project / name).exists():
            shutil.copy2(ARITH / project / name, out_root / name)
    lake = ARITH / project / "lakefile.toml"
    if lake.exists():
        (out_root / "lakefile.toml").write_text(update_lakefile(lake.read_text()))

    (out_root / "reverse_map.json").write_text(json.dumps(
        {k: dict(sorted(v.items())) for k, v in sorted(reverse.items())}, indent=2, sort_keys=True) + "\n")
    stats_doc = dict(sorted(stats.items()))
    stats_doc["scope_collisions"] = 0
    stats_doc["ambiguous_skipped_examples"] = skipped[:40]
    (out_root / "stats.json").write_text(json.dumps(stats_doc, indent=2, sort_keys=True) + "\n")
    print(f"{project}: {stats['files']} files -> {out_root}")
    for k in sorted(stats):
        print(f"  {k}: {stats[k]}")
    print(f"  ambiguous skipped: {stats['ambiguous_skipped']} (logged in stats.json)")
    return 0


def preview(project: str, rel: str) -> int:
    f = ARITH / project / "src" / rel
    if not f.exists():
        print(f"error: {f} not found", file=sys.stderr)
        return 1
    maps, decl_names = Maps(), load_decl_names()
    audit_scopes(maps, decl_names)
    fr = FileRenamer(f.read_text(errors="replace"), rel, maps, decl_names)
    sys.stdout.write(fr.run())
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--project", default="project-12")
    ap.add_argument("--file", help="preview a single file (relpath under src/)")
    ap.add_argument("--stdout", action="store_true", help="print preview instead of writing")
    args = ap.parse_args()
    if args.file:
        return preview(args.project, args.file)
    return process_project(args.project)


if __name__ == "__main__":
    sys.exit(main())
