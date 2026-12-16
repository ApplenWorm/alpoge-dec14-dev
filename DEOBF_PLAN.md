# De-obfuscation Plan — Alpöge–Anonymous–Claude Lean Proofs

## Empirical Baseline (Already Verified)

- **Repository layout**: `Arithmetic/` contains 15 separate Lean 4 (`v4.34.1`, Mathlib `d13f23b7`) projects (`project-01`..`project-13`, `project-zeros`, `project-zilber-pink`) proving 41 statements.
- **Massive cross-project deduplication**:
  - **100,481** total `.lean` files collapse to **39,600 unique content hashes** (35,529 unique relative paths).
  - `Q/`: **62** unique files across all 15 projects (`autoImplicit = true` in `lakefile.toml` — shared foundational layer).
  - `R/`: **498** unique files (used in `project-01`, `project-04`, `project-09`).
  - `P/`: **34,860** unique files (`autoImplicit = false`).
- **Global obfuscation dictionary**:
  - Identifiers `[vw]\d{6}` and module names `[PQR]/M\d{5}` are **globally consistent across all 15 projects** (including `project-zeros` and `project-zilber-pink`). De-obfuscating a symbol once unlocks it everywhere.
- **Dominant namespaces**:
  - `w439130` — 38,215 files (14/15 projects). Already anchored as **`Arithmetic`** via `Statements/FourTermEquationProvedA.lean`.
  - `w357961` — 32,309 files (**15/15 projects**). Shared core engine underlying every proof.
  - `w387988` — 6,165 files (12/15 projects).
  - ~15 smaller domain namespaces (1k–2.6k files each).
- **Surviving high-signal clues**:
  - **120 `rfl` anchor theorems** in `Arithmetic/*/src/Statements/*Proved*.lean` directly equate human-readable public definitions to obfuscated internal paths (e.g., `FourTermEquation.Arithmetic.PlaneOctic.HeightLe = _root_.w439130.w242815.w493557`).
  - All Mathlib imports/identifiers, type signatures, proof terms, module import DAG, many short local variable names (`row`, `cut`, `int`, `sd`, `key`, `ly`), and some un-obfuscated fragments (`Field`, `Comp`, `W.F`, `Val`, `.mono`, `.comp`) remain intact.
- **Tooling**: `python3`, `rg`, `jq` are available. `lean`/`lake`/`elan` are not currently installed (only needed for optional Phase 5 build verification).

---

## Ground Rules & Directory Layout

**Never modify anything inside `Arithmetic/`.** Keep it as a read-only mirror.

Create and maintain all working artifacts in:
- `tools/` — Python indexing, DAG analysis, anchor harvesting, and deterministic rewriting scripts
- `index/` — generated SQLite database (`index/repo.sqlite`) and summary reports (gitignored or regenerated cleanly)
- `maps/` — versioned human/agent-curated mapping tables:
  - `maps/namespaces.json` — `{ "<obf_ns_path>": { "name": "<readable>", "confidence": "exact|high|medium|low", "source": "<anchor|file|analysis>", "notes": "..." } }`
  - `maps/symbols.json` — `{ "<obf_id>": { "name": "<readable>", "kind": "def|theorem|lemma|structure|class|inductive|abbrev|local", "namespace": "<obf_ns>", "defined_in": "P/Mxxxxx.lean", "confidence": "exact|high|medium|low", "notes": "..." } }`
  - `maps/modules.json` — `{ "<P|Q|R>/Mxxxxx": { "path": "<Readable/Module/Path>", "summary": "...", "confidence": "..." } }`
- `docs/` — mathematical & architectural write-ups per layer and per project
- `deobf/` — deterministically materialized de-obfuscated Lean files (`deobf/<project>/...`)

---

## Phased Plan

### Phase 1: Global Index, Deduplication & Anchor Extraction (100% Scripted)
Build `tools/build_index.py` to scan all 15 projects once and produce `index/repo.sqlite`:
1. **Deduplicate files** by `(relpath, sha256)` and record project membership for every file/version.
2. **Parse the full import DAG** (`import` / `public import` → directed edges), compute topological layers, in-degree/out-degree, and hub modules.
3. **Extract the symbol table** for every `[vw]\d{6}`:
   - Declaration kind (`namespace`, `def`, `abbrev`, `structure`, `inductive`, `class`, `theorem`, `lemma`)
   - Defining module(s), enclosing namespace, type signature (strip proof bodies `:= by ...`), and cross-project reference count.
4. **Harvest all 120 `rfl` ground-truth anchors** from `Arithmetic/*/src/Statements/*Proved*.lean` via `tools/extract_anchors.py`:
   - Automatically seed `maps/namespaces.json` and `maps/symbols.json` with `"confidence": "exact"`.
5. **Emit initial structural reports** in `index/`:
   - Top 100 highest-in-degree modules globally and within `w357961` / `w387988` / `w439130`
   - Namespace hierarchy tree with file counts and project coverage
   - Per-statement transitive dependency counts

**Done when**: `index/repo.sqlite` builds cleanly in <60s, `maps/` is seeded with all `rfl` anchors, and summary reports are written.

---

### Phase 2: Bottom-Up De-obfuscation of `Q/` (62 Files)
`Q/` has only **62 unique files** and is imported by all 15 projects (e.g., `Q/M01956.lean` is a hypercube comparator/sorting network).
1. Topologically sort the 62 `Q/` files (leaves first) using `index/repo.sqlite`.
2. Inspect each file in order; name every namespace, type, `def`, `structure`/`class`, and major `theorem`/`lemma` in `maps/`.
3. Assign readable module paths in `maps/modules.json`.
4. Write `docs/Q-overview.md` explaining what `Q/` formalizes and what interface it exports to `P/`.

**Done when**: All 62 `Q/` files are mapped in `maps/` and documented in `docs/Q-overview.md`.

---

### Phase 3: Crack the Core Backbone (`w357961` + `w387988`)
Attack the 32k-file `w357961` engine by **interfaces and hubs**, not linearly:
1. Query `index/repo.sqlite` for:
   - All `structure`, `class`, `inductive`, and core `def` signatures in `w357961` and `w387988` (proof bodies stripped).
   - The top ~100 highest-in-degree hub modules.
   - The sub-namespace dependency graph (`w357961.w080701`, `w357961.v810778`, `w357961.v174784`, `w357961.w075803`, `w357961.w560388`, etc.).
2. Name every sub-namespace and core type/predicate/theorem in `maps/`.
3. Write `docs/core-engine.md` explaining the mathematical/computational architecture of `w357961` and how it connects to `Q/` and `w439130` (`Arithmetic`).

**Done when**: Every major sub-namespace and core abstraction in `w357961` and `w387988` is named and explained in `docs/core-engine.md`.

---

### Phase 4: First End-to-End Vertical Slice — `project-12` (`FourTermEquation`)
`project-12` is the smallest self-contained project (3,283 files, 1 main theorem: `FourTermEquation.Bound` via `P/M20912.lean`).
1. Trace the **top-down proof spine**: `Statements/FourTermEquationProvedA.lean` → `P/M20912.lean` → its 22 direct imports → major lemma milestones down to `w357961`/`Q/`.
2. Name all project-specific namespaces, definitions, and milestone theorems in `maps/`.
3. Write `docs/project-12-FourTermEquation.md`: a human-readable proof blueprint linking each mathematical step to exact Lean declarations.

**Done when**: The complete high-level proof of `FourTermEquation.Bound` is human-readable end-to-end.

---

### Phase 5: Deterministic Renamer & Optional Lean Verification
Build `tools/apply_map.py`:
1. Token-aware Lean renamer (word boundaries, dotted projections, `namespace`/`end`/`open`, `import [PQR].Mxxxxx` → readable module paths) that generates `deobf/<project>/` from `Arithmetic/<project>/` + `maps/`.
2. **Safety checks**:
   - Collision detector (no two distinct obfuscated IDs in the same scope map to the same name).
   - Reverse-lookup manifest so every renamed symbol maps back to its original `wNNNNNN`/`MNNNNN`.
3. *(Optional, once Lean v4.34.1 + `lake` are installed)*: run `lake exe cache get && lake build` on `deobf/project-12` to verify the de-obfuscation is 100% semantically preserving.

---

### Phase 6: Scale Out to Remaining Projects
Fan out per project/statement (parallelizable across subagents once `maps/` covers `Q/` and `w357961`):
1. `project-13` (`AbcInequalityFields`, `AbcInequalityRelative` — 3,176 files)
2. `project-11` (`AbcInequalityRationals`, `EffectiveRoth`, `EffectiveSubspace`, `MordellPlaneCurves` — 3,435 files)
3. `project-zeros` (`ArtinHolomorphy`, `DedekindConjecture`, `ExtendedRiemannHypothesis` — 6,525 files)
4. `project-zilber-pink` (`ZilberPinkConjecture`, `ZilberPinkHeights` — 12,611 files)
5. `project-01`..`project-10`

---

## Start Here (First Assignment for Next Agent)

Execute **Phase 1 and Phase 2**:
1. Write `tools/build_index.py` and `tools/extract_anchors.py`, run them to generate `index/repo.sqlite`, initial summary reports, and anchor-seeded `maps/*.json`.
2. Topologically traverse all 62 files in `Q/`, populate `maps/` for `Q/`, and write `docs/Q-overview.md`.
3. Do not modify anything in `Arithmetic/`.
