# DEOBF Phase 3 core engine curation

**Session ID:** ses_d82521922ffeLRMxw1sHnXcKji
**Created:** 12/16/2026, 12:07:58 PM
**Updated:** 12/17/2026, 12:44:25 AM

---

## User

Execute Phase 3 of DEOBF_PLAN.md (read DEOBF_PLAN.md, docs/method-and-scope.md, docs/Q-overview.md, and index/top_modules.md first). Do not modify anything in Arithmetic/. 
  │
  │ 1. Write tools/dump_core.py querying index/repo.sqlite to inspect w357961 (2,268 modules, 15/15 projects) and w387988 (3,215 modules, 12/15 projects):
  │     • Compute the sub-namespace dependency graph (depth ≤ 3) for w357961 and w387988, including edges from Q/ and outgoing edges to w439130 (Arithmetic) and w920300 (project-zeros).
  │     • Extract all class, inductive, and structure declarations (and core def/exported theorem signatures) in w357961 and w387988, plus the top ~50–100 hub modules by in-degree and the main export-boundary modules imported by w439130/w920300.
  │ 2. Read the hub and boundary modules bottom-up (using the already-named Q/ symbols) to determine what w357961 and w387988 actually do mathematically.
  │ 3. Follow the same reproducible curation pattern as Phase 2 (tools/core_names.py + tools/curate_core.py), using full-path-aware keys per docs/method-and-scope.md (0 full-name collisions, preserving anchor exact entries and Q entries), to populate maps/namespaces.json,   
  │ maps/symbols.json, and maps/modules.json for w357961 and w387988 hubs/interfaces.
  │ 4. Write docs/core-engine.md documenting:
  │     • The mathematical/computational architecture of w357961 and w387988
  │     • How each cluster builds on Q/'s 5 toolkits
  │     • The exact theorem/definition interface exported to w439130 (Arithmetic) and w920300 (project-zeros), with file/declaration citations and honest confidence levels.
  │ 5. Verify clean end-to-end regeneration: build_index → extract_anchors → curate_q → curate_core reproduces maps/*.json byte-identically with 0 collisions. 

---

## Assistant

_Thinking:_



Phase 3: mapping the core projects (w357961/w387988) without touching Arithmetic/. First reading the plan and Phase 2 pattern, then dumping their graphs.

**Tool: read**

**Input:**
```json
{
  "path": "DEOBF_PLAN.md"
}
```

Read file DEOBF_PLAN.md, lines 1-120
1: # De-obfuscation Plan — Alpöge–Anonymous–Claude Lean Proofs
2: 
3: ## Empirical Baseline (Already Verified)
4: 
5: - **Repository layout**: `Arithmetic/` contains 15 separate Lean 4 (`v4.34.1`, Mathlib `d13f23b7`) projects (`project-01`..`project-13`, `project-zeros`, `project-zilber-pink`) proving 41 statements.
6: - **Massive cross-project deduplication**:
7:   - **100,481** total `.lean` files collapse to **39,600 unique content hashes** (35,529 unique relative paths).
8:   - `Q/`: **62** unique files across all 15 projects (`autoImplicit = true` in `lakefile.toml` — shared foundational layer).
9:   - `R/`: **498** unique files (used in `project-01`, `project-04`, `project-09`).
10:   - `P/`: **34,860** unique files (`autoImplicit = false`).
11: - **Global obfuscation dictionary**:
12:   - Identifiers `[vw]\d{6}` and module names `[PQR]/M\d{5}` are **globally consistent across all 15 projects** (including `project-zeros` and `project-zilber-pink`). De-obfuscating a symbol once unlocks it everywhere.
13: - **Dominant namespaces**:
14:   - `w439130` — 38,215 files (14/15 projects). Already anchored as **`Arithmetic`** via `Statements/FourTermEquationProvedA.lean`.
15:   - `w357961` — 32,309 files (**15/15 projects**). Shared core engine underlying every proof.
16:   - `w387988` — 6,165 files (12/15 projects).
17:   - ~15 smaller domain namespaces (1k–2.6k files each).
18: - **Surviving high-signal clues**:
19:   - **120 `rfl` anchor theorems** in `Arithmetic/*/src/Statements/*Proved*.lean` directly equate human-readable public definitions to obfuscated internal paths (e.g., `FourTermEquation.Arithmetic.PlaneOctic.HeightLe = _root_.w439130.w242815.w493557`).
20:   - All Mathlib imports/identifiers, type signatures, proof terms, module import DAG, many short local variable names (`row`, `cut`, `int`, `sd`, `key`, `ly`), and some un-obfuscated fragments (`Field`, `Comp`, `W.F`, `Val`, `.mono`, `.comp`) remain intact.
21: - **Tooling**: `python3`, `rg`, `jq` are available. `lean`/`lake`/`elan` are not currently installed (only needed for optional Phase 5 build verification).
22: 
23: ---
24: 
25: ## Ground Rules & Directory Layout
26: 
27: **Never modify anything inside `Arithmetic/`.** Keep it as a read-only mirror.
28: 
29: Create and maintain all working artifacts in:
30: - `tools/` — Python indexing, DAG analysis, anchor harvesting, and deterministic rewriting scripts
31: - `index/` — generated SQLite database (`index/repo.sqlite`) and summary reports (gitignored or regenerated cleanly)
32: - `maps/` — versioned human/agent-curated mapping tables:
33:   - `maps/namespaces.json` — `{ "<obf_ns_path>": { "name": "<readable>", "confidence": "exact|high|medium|low", "source": "<anchor|file|analysis>", "notes": "..." } }`
34:   - `maps/symbols.json` — `{ "<obf_id>": { "name": "<readable>", "kind": "def|theorem|lemma|structure|class|inductive|abbrev|local", "namespace": "<obf_ns>", "defined_in": "P/Mxxxxx.lean", "confidence": "exact|high|medium|low", "notes": "..." } }`
35:   - `maps/modules.json` — `{ "<P|Q|R>/Mxxxxx": { "path": "<Readable/Module/Path>", "summary": "...", "confidence": "..." } }`
36: - `docs/` — mathematical & architectural write-ups per layer and per project
37: - `deobf/` — deterministically materialized de-obfuscated Lean files (`deobf/<project>/...`)
38: 
39: ---
40: 
41: ## Phased Plan
42: 
43: ### Phase 1: Global Index, Deduplication & Anchor Extraction (100% Scripted)
44: Build `tools/build_index.py` to scan all 15 projects once and produce `index/repo.sqlite`:
45: 1. **Deduplicate files** by `(relpath, sha256)` and record project membership for every file/version.
46: 2. **Parse the full import DAG** (`import` / `public import` → directed edges), compute topological layers, in-degree/out-degree, and hub modules.
47: 3. **Extract the symbol table** for every `[vw]\d{6}`:
48:    - Declaration kind (`namespace`, `def`, `abbrev`, `structure`, `inductive`, `class`, `theorem`, `lemma`)
49:    - Defining module(s), enclosing namespace, type signature (strip proof bodies `:= by ...`), and cross-project reference count.
50: 4. **Harvest all 120 `rfl` ground-truth anchors** from `Arithmetic/*/src/Statements/*Proved*.lean` via `tools/extract_anchors.py`:
51:    - Automatically seed `maps/namespaces.json` and `maps/symbols.json` with `"confidence": "exact"`.
52: 5. **Emit initial structural reports** in `index/`:
53:    - Top 100 highest-in-degree modules globally and within `w357961` / `w387988` / `w439130`
54:    - Namespace hierarchy tree with file counts and project coverage
55:    - Per-statement transitive dependency counts
56: 
57: **Done when**: `index/repo.sqlite` builds cleanly in <60s, `maps/` is seeded with all `rfl` anchors, and summary reports are written.
58: 
59: ---
60: 
61: ### Phase 2: Bottom-Up De-obfuscation of `Q/` (62 Files)
62: `Q/` has only **62 unique files** and is imported by all 15 projects (e.g., `Q/M01956.lean` is a hypercube comparator/sorting network).
63: 1. Topologically sort the 62 `Q/` files (leaves first) using `index/repo.sqlite`.
64: 2. Inspect each file in order; name every namespace, type, `def`, `structure`/`class`, and major `theorem`/`lemma` in `maps/`.
65: 3. Assign readable module paths in `maps/modules.json`.
66: 4. Write `docs/Q-overview.md` explaining what `Q/` formalizes and what interface it exports to `P/`.
67: 
68: **Done when**: All 62 `Q/` files are mapped in `maps/` and documented in `docs/Q-overview.md`.
69: 
70: ---
71: 
72: ### Phase 3: Crack the Core Backbone (`w357961` + `w387988`)
73: Attack the 32k-file `w357961` engine by **interfaces and hubs**, not linearly:
74: 1. Query `index/repo.sqlite` for:
75:    - All `structure`, `class`, `inductive`, and core `def` signatures in `w357961` and `w387988` (proof bodies stripped).
76:    - The top ~100 highest-in-degree hub modules.
77:    - The sub-namespace dependency graph (`w357961.w080701`, `w357961.v810778`, `w357961.v174784`, `w357961.w075803`, `w357961.w560388`, etc.).
78: 2. Name every sub-namespace and core type/predicate/theorem in `maps/`.
79: 3. Write `docs/core-engine.md` explaining the mathematical/computational architecture of `w357961` and how it connects to `Q/` and `w439130` (`Arithmetic`).
80: 
81: **Done when**: Every major sub-namespace and core abstraction in `w357961` and `w387988` is named and explained in `docs/core-engine.md`.
82: 
83: ---
84: 
85: ### Phase 4: First End-to-End Vertical Slice — `project-12` (`FourTermEquation`)
86: `project-12` is the smallest self-contained project (3,283 files, 1 main theorem: `FourTermEquation.Bound` via `P/M20912.lean`).
87: 1. Trace the **top-down proof spine**: `Statements/FourTermEquationProvedA.lean` → `P/M20912.lean` → its 22 direct imports → major lemma milestones down to `w357961`/`Q/`.
88: 2. Name all project-specific namespaces, definitions, and milestone theorems in `maps/`.
89: 3. Write `docs/project-12-FourTermEquation.md`: a human-readable proof blueprint linking each mathematical step to exact Lean declarations.
90: 
91: **Done when**: The complete high-level proof of `FourTermEquation.Bound` is human-readable end-to-end.
92: 
93: ---
94: 
95: ### Phase 5: Deterministic Renamer & Optional Lean Verification
96: Build `tools/apply_map.py`:
97: 1. Token-aware Lean renamer (word boundaries, dotted projections, `namespace`/`end`/`open`, `import [PQR].Mxxxxx` → readable module paths) that generates `deobf/<project>/` from `Arithmetic/<project>/` + `maps/`.
98: 2. **Safety checks**:
99:    - Collision detector (no two distinct obfuscated IDs in the same scope map to the same name).
100:    - Reverse-lookup manifest so every renamed symbol maps back to its original `wNNNNNN`/`MNNNNN`.
101: 3. *(Optional, once Lean v4.34.1 + `lake` are installed)*: run `lake exe cache get && lake build` on `deobf/project-12` to verify the de-obfuscation is 100% semantically preserving.
102: 
103: ---
104: 
105: ### Phase 6: Scale Out to Remaining Projects
106: Fan out per project/statement (parallelizable across subagents once `maps/` covers `Q/` and `w357961`):
107: 1. `project-13` (`AbcInequalityFields`, `AbcInequalityRelative` — 3,176 files)
108: 2. `project-11` (`AbcInequalityRationals`, `EffectiveRoth`, `EffectiveSubspace`, `MordellPlaneCurves` — 3,435 files)
109: 3. `project-zeros` (`ArtinHolomorphy`, `DedekindConjecture`, `ExtendedRiemannHypothesis` — 6,525 files)
110: 4. `project-zilber-pink` (`ZilberPinkConjecture`, `ZilberPinkHeights` — 12,611 files)
111: 5. `project-01`..`project-10`
112: 
113: ---
114: 
115: ## Start Here (First Assignment for Next Agent)
116: 
117: Execute **Phase 1 and Phase 2**:
118: 1. Write `tools/build_index.py` and `tools/extract_anchors.py`, run them to generate `index/repo.sqlite`, initial summary reports, and anchor-seeded `maps/*.json`.
119: 2. Topologically traverse all 62 files in `Q/`, populate `maps/` for `Q/`, and write `docs/Q-overview.md`.
120: 3. Do not modify anything in `Arithmetic/`.

**Tool: read**

**Input:**
```json
{
  "path": "docs/method-and-scope.md"
}
```

Read file docs/method-and-scope.md, lines 1-125
1: # Method, scope, and findings that affect later phases
2: 
3: This note records how Phase 1 (index + anchors) and Phase 2 (Q/) were built, what the
4: tools do and do not guarantee, and several empirical findings that contradict or qualify
5: assumptions in `DEOBF_PLAN.md`. Later phases (core engine, vertical slices, renamer) should
6: read the contested-leaf warnings before keying anything by bare leaf id.
7: 
8: ## Rebuild (order matters)
9: 
10: ```bash
11: python3 tools/build_index.py      # index/repo.sqlite + index/*.md summaries (~28 s)
12: python3 tools/extract_anchors.py  # seeds maps/ from rfl anchors, refreshes anchors table
13: python3 tools/curate_q.py         # applies tools/q_names.py (Q names) on top of the anchor seed
14: ```
15: 
16: `Arithmetic/` is never written. `index/repo.sqlite` and `index/q_signatures.txt` are
17: gitignored. Running `extract_anchors.py` after `curate_q.py` is safe for curated entries
18: (source `file`/`manual` is kept), but the three anchor/Q leaf collisions below regain their
19: `q_alternatives` only when `curate_q.py` is re-run, so always finish with `curate_q.py`.
20: 
21: ## Phase 1 numbers (verified by running the tools)
22: 
23: - 100,481 file instances in 15 projects; 39,600 unique contents (sha256);
24:   39,616 distinct `(relpath, sha256)` variants; 35,529 distinct relpaths/modules.
25: - Layers: P 96,952 instances / 34,860 modules; Q 903 / 62; R 2,490 / 498;
26:   Statements 119 / 107 (module names collide across projects, see below); root 17 / 2.
27: - 402,484 declaration rows and 122,097 import rows across distinct variants.
28: - 282,309 distinct obfuscated ids referenced; 217,006 of them also occur as a declared
29:   base name somewhere. Most declaration leaves are proof-local lemmas used only in their
30:   own file, so leaf counts are large and "declared somewhere" is a weak signal.
31: - Canonical module graph is acyclic (topo layers 0–271). The *union* graph (edges unioned
32:   over variants of a module) has cycles involving 150 modules; this is an artefact of
33:   mixing variants across projects (notably `Statements/*`, whose module names recur in
34:   several projects with per-project contents).
35: 
36: ## Graph choices (two graphs, deliberately)
37: 
38: - **Canonical-variant graph**: one content per module (the variant with the most file
39:   instances; ties broken by sha). Used for topological layers and for `index/q_modules.tsv`.
40:   Zero unplaced nodes.
41: - **Union graph**: edges unioned over all variants. Used for in-degree/hub rankings and for
42:   per-statement transitive counts in `index/statement_dependencies.*`. Those counts are
43:   therefore slight over-approximations when a statement's own modules have variants in
44:   other projects (e.g. project-12's closure counts 23 modules that are not files in
45:   project-12). Per-variant edges are preserved in the `imports` table
46:   (`src_relpath`, `src_sha256`) for exact per-project queries.
47: 
48: ## Parser limits (indexing only, not a Lean substitute)
49: 
50: Declarations are recovered with a line-oriented regex plus a namespace/section scope
51: stack. Signatures are truncated at the first `:=` and capped (12 lines / 700 chars).
52: Consequences: the signature of a declaration whose binder defaults contain `:=` is cut
53: early; equation-compiler definitions (`def f | pat => ...`) get only a head signature;
54: structure fields are not extracted as declarations (they are documented by hand for Q in
55: `docs/Q-overview.md`); declarations reached only via multi-line attributes may be missed.
56: Counts above should be read with that tolerance (±a few hundred declarations).
57: 
58: ## Anchors: suffix alignment is the design
59: 
60: `tools/extract_anchors.py` finds 431 equality occurrences in the 56 `*Proved*.lean`
61: files, covering 322 unique (readable-suffix, obfuscated) pairs — i.e. the plan's "120 rfl
62: anchor theorems" unpack to 431 component equalities, usually grouped in conjunctions.
63: In 430 occurrences the readable path has exactly one more component than the obfuscated
64: path: the leading statement-root component (e.g. `FourTermEquation.Arithmetic.PlaneOctic.HeightLe`
65: vs `w439130.w242815.w493557`). Suffix alignment after dropping that root is therefore
66: exact, and every full obfuscated path maps to a unique readable suffix except
67: `w439130.w330191` (`Arithmetic.cRel` vs `Arithmetic.kappa1`). The one equal-length case is
68: `ExtendedRiemannHypothesis.Statement = w920300.w740790`, where the root itself aligns.
69: 76 proper namespace-prefix paths and 302 anchored leaves are seeded at confidence `exact`;
70: `maps/namespaces.json` (path-keyed) is authoritative over `maps/symbols.json` (leaf-keyed)
71: where they disagree.
72: 
73: ## Finding: leaf ids are not globally unique names
74: 
75: The plan's premise that an id "unlocked everywhere" holds for most anchored leaves, but
76: there are systematic exceptions that any renamer must handle by full path/position:
77: 
78: - **Anchor-contested leaf**: `w330191` is `cRel` in one project and `kappa1` in another
79:   (both directly under `w439130`). This is also the single full-path conflict.
80: - **Role-contested ids**: `v992012` is the leaf `Bounded` but the namespace component
81:   `BoundedDegree`; `v819083` is the leaf `Points` but the namespace component `PointBounds`.
82:   A componentwise leaf dictionary would rename these wrongly; path-keyed mappings are exact.
83: - **10 Q-internal contested leaves** (same leaf, different proposed names in different Q
84:   namespaces): `v036057, v121055, v233583, v376620, v609327, w220534, w317477, w431753,
85:   w488775, w499190` — listed with contexts in `index/q_curation.md`.
86: - **3 Q-vs-anchor collisions**, kept anchor-exact with Q alternatives recorded in
87:   `maps/symbols.json`: `v089970` (anchor `arithmeticAction` vs Q `matAct`),
88:   `v439092` (anchor `cone` vs Q `tangentSpace`), `v655071` (anchor `count` vs Q
89:   `exists_wtSeries_bound`).
90: - Conversely, most leaves *are* reused with the same meaning across namespaces
91:   (pattern lemmas such as `v078602` = finite-sum closure, `v227210` = product closure,
92:   `w881442` = triangle, `w236842` = bound), which is what makes the Q naming in
93:   `tools/q_names.py` mostly leaf-based with explicit full-name overrides.
94: 
95: `maps/symbols.json` therefore uses leaf keys with `namespaces` lists and `alternatives`
96: for contested leaves, deviating from the plan's single-`namespace` sketch where the data
97: requires it. Entries keep the plan's fields (`name/kind/namespace/defined_in/confidence/
98: source/notes`) plus extras (`kinds`, `namespaces`, `defined_in_modules`, `alternatives`).
99: 
100: ## Finding: Q has two content variants
101: 
102: For 56 of the 62 Q modules there are two distinct texts under the same relpath: a majority
103: text used by project-01…project-13, and an alternate proof text shared by
104: project-zilber-pink and, for the 35 files it contains, project-zeros. The alternate text has identical declarations for
105: most files but adds 23 private helper declarations (listed at the end of
106: `tools/q_names.py`). `tools/curate_q.py` names declarations from **all** variants
107: (1,298 declaration rows; 1,142 obfuscated-leaf, 563 distinct leaves; 0 missing, 0
108: full-name collisions after curation). The alternate variant of Q/M59716 additionally
109: appears in a third text (three variants total for that one module).
110: 
111: ## Interface from P into Q (for Phase 3)
112: 
113: Only 108 distinct P modules import Q directly (variant-level count), yet every
114: statement's transitive closure reaches all 62 Q modules (35 in project-zeros): the core
115: P hubs re-export the Q interface transitively. The most directly imported Q modules are
116: M31110 (50 P importers; memI/coeffScale Witt lemmas), M54411 (19), M32042 (13),
117: M18194 (12) and M15210 (10). Phase 3 should therefore expect Q names to surface mostly
118: through `w357961`/`w439130` P files rather than direct imports.
119: 
120: ## What Phase 1 does not do
121: 
122: No Lean build (per plan, `lean`/`lake` are unavailable here), no renaming (Phase 5), and
123: no semantic proof checking of the anchor equalities beyond the recorded `rfl` occurrences
124: in the source. Declaration signatures in the index are regex-derived (see limits above);
125: exact statements for Phase 3/4 work should be read in the source files.

**Tool: read**

**Input:**
```json
{
  "path": "docs/Q-overview.md"
}
```

Read file docs/Q-overview.md, lines 1-384
1: # Q/ overview — the 62-file foundational layer
2: 
3: Phase 2 of `DEOBF_PLAN.md`. Scope: every `.lean` file under `Q/` in every project
4: (62 modules; 35 of them also in `project-zeros`), in topological order of the Q-internal
5: import graph (canonical-variant layers 0–16; see `index/q_modules.tsv`).
6: All 1,298 declarations across both Q content variants are named in `maps/`:
7: 572 majority-variant obfuscated-leaf declarations (539 leaves) plus the alternate
8: variant's private helpers, with 0 missing and 0 full-name collisions
9: (`index/q_curation.md`, `tools/q_names.py`). Declarations whose leaf was already
10: readable in the source (80 majority-variant; e.g. `Cone`, `ev`, `shift`, `Lift`,
11: `Spec`, `Base`, `Val`, `cat`) need no renaming and are listed by their source names below.
12: 
13: Naming honesty: readable names here are **proposals inferred from each definition or
14: statement**, not recovered originals. Confidence per symbol is in `maps/symbols.json`
15: (`exact` only for the already-readable leaves and the `Comp`/`W` namespaces;
16: `high` when the definition/statement determines the concept; `medium` for descriptive
17: theorem names; `low` for opaque predicates). Namespace and module readable paths are
18: invented descriptive names (root paths `Kernel`, `Witt`, `Metric`, `Perm`, `FinField`,
19: `Sat` are guesses at grouping, marked `medium`/`low` in `maps/namespaces.json`).
20: Two content variants exist (see `docs/method-and-scope.md`): a majority text
21: (project-01…13) and an alternate proof text (project-zilber-pink, and project-zeros
22: where present) with identical declarations except 23 extra private helpers, all named.
23: 
24: ## The five clusters
25: 
26: Q is not one theory: it is five interlocking toolkits, cross-importing at the top
27: layers. In dependency order (leaves first):
28: 
29: ### 1. Kernel / Cone / seminorms — namespace `w552359` (proposed `Kernel`)
30: 
31: Files: M15940, M19235, M38425, M29380, M51274, M38184, M67946, M79276, M49307,
32: M15507, M09019, M04940, M11302 (Base), M87013 (Sort, see cluster 4).
33: 
34: - `Cube n := Fin n → ZMod 2` (leaf `v188849`, abbrev) is the hypercube; `walsh`
35:   (`w049739`) is its character matrix `(-1)^(x·y)` over any field, with
36:   bicharacter/orthogonality lemmas (M79276, M15507: orthogonality, Fourier expansion
37:   `fourier_expansion`, a shift-existence bound `exists_shifts_bound`).
38: - `ind p := if p then 1 else 0` (`v777704`, also the same leaf in `Comp` over `ZMod 2`).
39: - `subord S T` (`v949032`): `∃ A : V → X → Y → K, ∀ x, S x = ∑ y, (∏ v, A v (x v) (y v)) * T y`
40:   — S is obtained from T by local (per-coordinate) operations. Bundled version has scoped
41:   notation `≼` on `Bundle K V` (`w662671`: a type `X` with `[Fintype X]` and a kernel
42:   `f : (V → X) → K`; constructor `mkBundle`/`w482155`; `pairProd` `w595371` is the bundle
43:   multiplication). API: `trans`, `refl` (`v419109`), `sub'`/`move`/`push`, factor forms.
44: - `Subadditive ψ` (`v100803`): monotone for `≼`, subadditive, zero on 0.
45:   `Multiplicative φ` (`w467740`) extends it with `φ 1 = 1` and `φ (S * T) = φ S * φ T`.
46:   The set of Subadditive ψ is a `Cone`; a Cone can be cut down by any family of ratio
47:   inequalities (`subcone`, `v036057`), ε-approximate inequalities exactified by an
48:   ultrafilter limit (`exists_exact`, `v054060`), and every slice element has a
49:   multiplicative refinement up to the inequalities (`v100803.v657442` in M38425,
50:   via Cone's `exists_multiplicative` `v490912`).
51: - `Cone c C` (M19235, readable name `Cone`): a closed cone of functions `M → ℝ`
52:   (add, nonneg scale, right-translation `tr`, commutation/one laws, and the bound field
53:   `w236842` → proposed `bound`: `0 ≤ f U ∧ f U ≤ c U * f 1`). The slice `{f ∈ C | f 1 = 1}`
54:   is compact (`compactSlice`); a dichotomy lemma (`le_or_ge`, `w768470`) feeds the
55:   multiplicative-refinement theorem.
56: - Log-distances from a Multiplicative φ: `g φ u v w := log₂ φ (eqIndTriple-indicator on Bool)`
57:   and `d φ u v := g φ u v v` (both already readable as `g`, `d`). `eqInd` (`v482476`) is the
58:   indicator that an assignment is constant on a finset `Q`; `eqLog` (`w648733`) is its
59:   log₂ φ-value. Key identities: `eqLog_pair` (`{u,v} ↦ d`), `eqLog_triple` (`{u,v,w} ↦ g`),
60:   `card_pow_eqLog`, and the quadruple condition `quadCond` (`w345583`, M04940): for
61:   `d φ` there is a weight `l` with two max-branches bounding `l * d a c + m * d b e`.
62:   This is the same inequality that appears as a field of `MetricLike` in cluster 3.
63: - `ν' T U` (readable, M09019): the least `J` such that `U.f` is a sum of `J` kernels each
64:   subordinate to `T` (`sumOf`, `w557501`); it is itself Subadditive
65:   (`nu'_subadditive`), and domination by all Multiplicative φ implies a bound `J ≤ 2^m`
66:   after `prodPow` (`bound_exists`, `v757872`).
67: - Extension: `up`/`push` (readable, M49307) move kernels along index maps; a Multiplicative
68:   φ extends to a larger index type (`extend`, `w467740.w392675`) with averaged `d`.
69: - `Base K Y` (readable, M11302): distances of the form `s * d φ (f x) (f y)` for
70:   Multiplicative φ — the seed set whose closure becomes `Spec` in cluster 3.
71:   `extendGeodesic` (`Base.v609327`) adjoins geodesic points `(x,y,r)` with ε-error.
72: 
73: ### 2. Witt-vector polynomial elimination — namespace `w548559` (proposed `Witt`)
74: 
75: Files: M94296, M32042, M36501, M15210, M18194, M19258, M49862, M90070, M56470,
76: M07981, M11001, M28248, M28478, M31110, M38002, M56457, M54146, M54411, M57844,
77: M97701, M28486, M43683, M63624, M77866, M63779, M85062, M62093. This is the largest
78: cluster and the Q interface most used directly by P (M31110 alone has 50 direct P importers).
79: 
80: Core objects (M32042 unless noted):
81: 
82: - `Filtration S` (`w560912`): `F : ℤ → AddSubgroup S`, `(1) ∈ F 0`, graded multiplication.
83:   Field names are already readable (`F`, `one`, `mul`).
84: - Weight predicates on `MvPolynomial σ R`: `wtDegLE w N P` (`w821299`):
85:   all support weights `≤ N`; `wtDegGE w s P` (`w423888`): all `≥ s`. Full closure API in
86:   M18194 (mono/C/add/neg/smul/sum/mul/prod, divisor forms over a domain),
87:   `wtd` = `weightedTotalDegree` (Mathlib) identifies wtDegLE with `wtd P ≤ N` (`w738450`),
88:   and `homogenize` (`v246913`, M18194) `X v ↦ C (X v) * X^(w v)` whose coefficients are the
89:   weighted homogeneous components; wtDegGE iff `X^s ∣ homogenize P` (`w290946`).
90: - `mvFiltration` (`w178168`, M18194) and `polyFiltration` (`w757011`, M28248) are the
91:   Filtrations on `MvPolynomial σ R` and on `(MvPolynomial σ R)[X]` from an integer weight;
92:   `boundedFiltration` (`w844877`, M28486) is the constant filtration from
93:   `supported {v | v.2 ≤ m}`; `homogeneousFiltration` (`w011382`, M63624) is the exact-weight
94:   filtration. `aeval_mem` (`w560912.w380315`) is the workhorse: graded substitutions land
95:   in the right grade.
96: - Variables are indexed by `V n := Fin n × ℕ` (readable `V`), i.e. Witt components
97:   `X (i,j)`. Six weight functions (all in M32042): `powWt` `p^j`, `powWtComp` (component i),
98:   `poleWt` (component i0, j≠0), `singleWt` (indicator of (i,0)), `succPowWt` `(j+1)p^j`,
99:   `mulPowWt` (`1` at j=0 else `j·p^j`), and `rankFn` (`w184331`) `(i,j) ↦ j*n+i`, used as
100:   the rank `rk` below.
101: - Witt-vector membership predicates for a Filtration Φ: `memI Φ γ m a` (`w265716`):
102:   `∀ j ≤ m, a.coeff j ∈ Φ.F (γ * p^j)`; `memR Φ γ m a` (`w790130`):
103:   `∀ j ≤ m, a.coeff j ∈ Φ.F ((γ+j) * p^j)`. (The names `memI`/`memR` are inferred from the
104:   readable transfer lemmas `toR`/`toI` in M54411.) Closure API in M31110/M54411:
105:   zero/one/add/neg/mul/pow/sum, teichmuller membership, matrix action `matAct`
106:   (`v089970`: `B.mulVec z` over Witt vectors via `baseChange` `w220534`), and
107:   truncation-agreement transfer. Supporting Witt constructions: `varWitt`
108:   (`w548559.w317477`, `mk fun j => X (i,j)`), `wittOneSeq` (`w261492`),
109:   `wittMonomial` (`w667821`), `coeffScale` (`v401834`, M31110:
110:   `mk fun j => x^(p^j) * a.coeff j`, proved equal to `teichmuller x * a` in general),
111:   basis vectors `vTeich p i x` (`w326395`, M54411: `V^i (teich x)`), graded subrings
112:   `filSubring`/`liftSubring` and the shifted Witt lift `shiftWitt` (M31110).
113: - Evaluation: `ev k z : MvPolynomial (V n) k →ₐ[k] S` (readable `ev`, M32042) evaluates at
114:   Witt coefficients `(z v.1).coeff v.2`; `trans z` (readable) is `ev` at
115:   `baseChange (z i) + varWitt i`; `shift i` (readable) is `ev` into `(MvPolynomial)[X]`
116:   at `C-map(varWitt) + (if i' = i then teich X else 0)`. Compatibility under ring maps is
117:   M97701; `derivOfShift` (`w107538`, M63624) is the derivation `P ↦ (shift i P).coeff 1`.
118: - Abstract systems (M32042, section Abstract): `rankLower rk τ` (`w279396`):
119:   `τ (X v) − X v` supported on lower ranks; `SubstSystem w rk T` (`w633124`): a family
120:   `T : α → (MvPolynomial →ₐ (MvPolynomial)[X])` with fields (obfuscated source names in
121:   parentheses): `w_pos` (`w030100`: `∀ v, 0 < w v`), `rk_injective` (`w165958`:
122:   `Function.Injective rk`), and readable `zero/hom/supp/ker`;
123:   `commT` (`w469112`): τ commutes with T-coefficients. M63624 proves the shift family is a
124:   SubstSystem (`shift_isSystem`) and `trans` is rankLower + commT. M28248 derives the
125:   coefficient consequences (weight/support bounds, a non-divisibility existence lemma).
126: - Derivations on Witt variables (M19258 Theta/Dc, M56470 Main): `isolate v` (`v384309`)
127:   views `MvPolynomial σ k` as polynomials in `X v` over the rest; `coeffsIn` (`w584355`)
128:   tracks coefficient subalgebras; `derivCoeff δ` (`w685942`) is coefficientwise derivation
129:   with the chain rule `deriv_eval`. For the specific derivation `D` of M56470 (recursion
130:   from ghost-component identities in M90070), everything is supported on
131:   `prefixSet i j = {v | v.1 ≠ i ∨ v.2 < j}` (`w499190` there) and `D` preserves it;
132:   `indepOf i f` (`v267199`: all `pderiv (i,l) f = 0`) interacts via `kernel_eq`, culminating
133:   in `pderiv_eq_zero` (`w521432`: `D F = 0 → ∀ j, pderiv (i,j) F = 0`) and
134:   `not_irreducible` (`w386705`).
135: - Resultants (M07981): Taylor-shift invariance and wtDegLE/wtDegGE bounds for resultants
136:   and Sylvester entries; `isolateMap` coefficient bounds are M11001.
137: - Local algebra at a point (M38002): `Loc Φ τ` (readable structure: monotone Φ, `τ ≠ 0`,
138:   `τ ∈ Φ.F (−1)`, `τ⁻¹ ∈ Φ.F 1`, and `loc`: units of F 0 plus F(−1) stay units), with
139:   `Φ.U c` (readable `U`: `c ≠ 0 ∧ c ∈ F 0 ∧ c⁻¹ ∈ F 0`). For `RatFunc k` at `a ∈ k`,
140:   `localFiltration` (`w513031`, from `poleSubgroup` `w672367`) is a Loc for `τ = X − a`
141:   (`exists_loc`, `w724722`), and uniform divisibility of evaluations gives coefficient
142:   divisibility (`pow_dvd_coeff`, `w179378`, via `linear_eval` `w251190`).
143: - Counting series: `ExpFn n m := Fin n × Fin (m+1) → ℕ` (`v174850`, abbrev) and
144:   `wtSeries x w A := ∑' a, if A a then x^(a.wt w) else 0` (`v296260`, M32042), where
145:   `a.wt w` (readable `wt`) is the weighted sum. M15210/M49862/M56457/M57844 develop the
146:   ENNReal geometric-series estimates (multivariate geometric tsum, tail sums, comparison
147:   at `z^(2T) = 2⁻¹`), including `exists_wtSeries_bound` (`v655071`, M57844).
148: - The good polynomial: `GoodPoly` (`v052606`, M32042) packages, for a matrix family `B'`,
149:   parameters `m μ₁ μ₂ T` and `P ≠ 0`: support in `{v.2 ≤ m}`, a degree bound, and three
150:   substitution bounds (`up`/`lo`/`pole` fields, already readable). M85062 constructs one:
151:   bounded exponents `ExpFn`, `polyOf` (`v185148`) assembling a polynomial from a finitely
152:   supported exponent function, three constraint index types (`ltType`/`gtType`/`midType`,
153:   sum `constraintType`), and a vanishing linear system whose solvability is the counting
154:   estimate; capstone `exists_goodPoly` (`w019377`).
155: - Elimination milestones: `gen` (readable, M28478) factors `P = U * P₁` with `U ∣ H^r`,
156:   `s * wtd H ≤ 2 * wtd U`, and multiplicities in `P₁` below `s/2`; `split` (readable)
157:   bounds `wtd H ≤ 2M`; `elim` (readable, M54146) produces, from coprime `P Q` of equal
158:   weighted degree supported below rank `l+1`, a nonzero `R` supported below rank `l` with
159:   controlled degree and with wtDegGE of `τP, τQ` transferring to `τR` — the rank-descent
160:   step. `exists_relPrime` (`w613539`, M28248) and `exists_H` (`w137133`, M77866) are the
161:   companion existence steps under SubstSystem hypotheses; `M63779` (`ev_mem_loc`,
162:   `v233583`) is the evaluation-membership theorem combining GoodPoly with a Loc.
163: 
164: ### 3. Metric axioms, Spec, and tangent/flattening — namespaces `v921748.M`, `v921748`, `w451774.w207321`
165: 
166: Files: M65999, M59716, M11302 (Base, cluster 1), M76212, M64183, M92097, and the
167: coefficient engine M96161 (namespace `v921748` root).
168: 
169: - `between d x y r c` (`v445937`): `d x c = r * d x y ∧ d c y = (1−r) * d x y`.
170: - `MetricLike S` (`w879582`, M65999): a predicate `S` on distance-like functions closed
171:   under: `self` (diagonal 0), `comm` (symmetry), `triangle` (`w881442`), `pull` (pullback
172:   along any map), `scale` (positive rescaling), `lim` (pointwise/filter limits),
173:   `quadCond` (`w345583`: the four-point max-inequality quantified over all `m v`), and
174:   `sat` (saturation: embed into a space with exact between-points `m x y r` satisfying
175:   convexity estimates). Derived API: nonnegativity, uniqueness of between-points up to
176:   distance 0 (`betweenUnique`), convexity of betweenness (`conv`, readable).
177: - `isometricLine d γ` (`w207321`): `d (γ s) (γ t) = |s − t|` on `[−1,2]`;
178:   `distProfile S L` (`w931289`): `L s = d (γ s) A` for some isometric line in an S-space
179:   and point A. Profiles are 1-Lipschitz, convex (`convexOn`), and have a directional
180:   slope `β` (`slope_limit`); `flatten_metric` (`w098123`) builds a flat S-distance on
181:   `ℝ≥0 × ℝ≥0`, and `flat` (readable) extracts a norm-like `N` with `N (0,−1) = L 0` and
182:   `N (a,−1) ≤ L a` (`isNormFn` `w536022`: difference-distance is in S, positively
183:   homogeneous, `N (1,0) = 1`; hence `add`/`neg` for N and the parallelogram law
184:   `parallelogram` in M76212).
185: - Tangent spaces: `tangentCurve d o z` (`w488775`, M65999): `∃ C, ∀ᶠ e → 0⁺, d o (z e) ≤ e * C`
186:   (O(e)-curves at o). `tangentSpace` (`v439092`) builds an S-distance on these germs as the
187:   ultralimit of `e⁻¹ * d (z e) (z' e)`, characterized by liminf/limsup inequalities.
188: - `Spec K Y D` (readable, M59716): `D ∈ closure (Base K Y)` — distances obtained as limits
189:   of cluster-1 Base distances. `spec_axioms` (`w453991`): `Spec K` is MetricLike; every
190:   axiom is proved by closure_minimal/transport from Base (the `sat` axiom uses
191:   `extendGeodesic` and the closed-set ultrafilter lemma `closure_exists` in M11302).
192: - Saturation exactness and CAT: in `Sat.Line` (`w451774.w207321`, M92097), `satExact`
193:   (`v609327`) upgrades saturation to equality `E (m x y r) (m x y r') = |r−r'| * D x y`, and
194:   `cat` (readable) is the CAT(0)-style inequality
195:   `D c z² ≤ (1−r) D x z² + r D v z² − r(1−r) D x v²` for a between-point c.
196:   M64183 (`marginal`/`restrictV` kernel operations, plus `line_ineq` and `quad_ineq` for
197:   Spec distances) adapts the kernel marginalization of cluster 1 to this setting.
198: - The key inequality: `keyIneq d x y θ …` (`w165290`, M76212) is the concrete quadratic
199:   inequality (see definition) that (a) holds for `d φ` of every Multiplicative φ
200:   (`keyIneq_of_multiplicative`, proved via the coefficient engine below and level-set
201:   cardinalities `card_levelSet_le`/`pow_card_le`/`exists_exponent`), and (b) therefore
202:   holds at `θ = 1` for every Spec distance (`keyIneq_of_spec`, by closure).
203: - Coefficient engine (M96161, root namespace): `matCoeff M I J` (`v071449`) is the
204:   coefficient of `∏ c, (linPoly (M c))^(I c)` — a permanent-like coefficient functional,
205:   with a congruence principle (`rel`, readable), permutation equivariance, and a
206:   Bool-splitting factorization. The polynomials `H` (readable, recursive in `K[X]`) satisfy
207:   an orthogonality/divisibility relation (`pow_dvd_H`), yielding `factorable`
208:   (`v031281`) pieces and the identity decomposition `partitionOfOne` (`v629579`):
209:   the identity matrix on level sets is a sum of factorable matrices with a symmetry.
210:   This is the combinatorial input to `keyIneq_of_multiplicative`.
211: 
212: ### 4. Permutations, encodings, and the sorting network — namespace `w933934` (proposed `Perm`), plus `Comp`, `W`, `Kernel.Sort`
213: 
214: Files: M04127 (W), M17382/M82482 (Comp), M72748, M50374, M46942, M05996, M04138,
215: M10576, M58372, M01956 (spec), M87013 (proof, in `Kernel.Sort`).
216: 
217: - `W.F := ZMod 2` (readable, M04127). `Comp.encode` (`w733006`, M17382) is
218:   `finFunctionFinEquiv : (Fin n → F) ≃ Fin (2^n)` read as a number (`∑ (a i).val * 2^i`),
219:   with `decode` (`w687516`, M82482) its inverse; `Comp.dependsOne` (`w843220`): a function
220:   `(ι → F) → F` of the form `x ↦ φ (x i)` for a computable unary φ — closed under
221:   post-composition, reindexing, constants, projections, and dependent if.
222: - `dependsLE A φ` (`w153461`, M72748): φ depends on at most `A` coordinates; the usual
223:   closure API (mono/combine/proj/const). `cardPowLE z c ι` (`w943200`): `card ι ≤ z^c`
224:   (z ≥ 2), closed under products/sums. Small arithmetic bounds (`pow_le_pow_of_ge_two`,
225:   `add_le_pow`, `mul_le_pow`, `le_pow_self`) support the counting.
226: - `Config` (`v479324`, M46942): record `(s, A, S, enc : Fin z ↪ W, hs : 1 ≤ s)` with
227:   capacity `boundFn Γ c := 2^c * (S + z^c)` and update `up` (readable).
228: - Permutation systems: `Lift π π' ε v` (readable, M05996): `π k (ε (o,f)) = ε (π' k o, f + v k o)`
229:   with `v` vanishing at fixed points of `π'`. `prodPerm` (`w313531`, M10576) is the
230:   product permutation on `X' × H`; `fiberPerms e` (`w145145`, M58372) is the centralizer
231:   of second-factor translations under `e : Y × Z ≃ X`, characterized by
232:   `p (e (y,w)) = e (σ y, w + v y)` (`mem_fiberPerms_iff`). `fiberDecomp n s π`
233:   (`v735472`): π decomposes over `≤ n` fibers times a cube `Cube s ≃ X` with all `π k` in
234:   `fiberPerms`. The `unfold` lemma (readable, M58372) reduces a decomposition at
235:   `s + finrank (ZMod 2) F` to a Lift at `s`. Supporting pieces: a coloring lemma
236:   (`exists_coloring`, needs `2|D| < |C|`, M05996), label types for the encoding
237:   (`labelType`/`quadType`/`tripleType` and their permutations, M04138 — the least
238:   transparent file in Q; see table), a residue-counting bound (`modCount_le`, M82482),
239:   and a linear separator over cubes (`linearSeparator`, M58372).
240: - Sorting network: `cmpStep l it p` (`w085452`, M01956): compare `it p` with `it (p + l.1)`,
241:   taking min if bit `l.2` of `p` is 0 and max otherwise. `sorts key L it` (`v424760`):
242:   running the comparator list `L` sorts `it` stably w.r.t. `key` (recursively: at each step,
243:   key-equal points stay key-equal only if already equal). The existence statement
244:   `sortingExists` (`w331293`): for every `u` there is a list of length `≤ (u+1)²` sorting
245:   every assignment for every monotone key.
246:   The proof (M87013, `Kernel.Sort`) builds three recursive lists — `pairList`
247:   (`v908000`: head step then lift), `sortList` (`v563531`: lift ∘ head ∘ lift of pairList),
248:   `mergeList` (`w564904`: head then lift) — and shows: `sortList` makes every assignment
249:   monotone in the numeric cube value `val` (`valMono_sortList`, via the level-interval
250:   invariant `levelInterval` and threshold characterization), and `mergeList` then gives
251:   key-injectivity (`key_inj_of_merge`). `sorting_proved` (`w178139`) assembles
252:   `sortList ++ mergeList` (length `≤ u² + u ≤ (u+1)²`) to prove `sortingExists`.
253: 
254: ### 5. Finite-field walk — namespace `w983227` (proposed `FinField`)
255: 
256: Files: M96863, M84779, M11462, M63675 (the last also imports the Walsh/Fourier file M15507).
257: 
258: - `Val` (readable class, M96863): packages a finite field — fields `K` (readable),
259:   `[w674330 : Field K]` and `[w399631 : Fintype K]` (proposed field names `fieldK`/`fintypeK`;
260:   only documented here, not in `maps/symbols.json`). The file opens `Comp` and `W`:
261:   downstream, `Φ : (ι → F) → 𝕂` are functions from bit-assignments to the finite field.
262: - `rankOf S j` (`v857391`, M84779): the rank of `j` among `{i | S i}` under
263:   `Fintype.equivFin`, with `rankOf_lt` and injectivity on `S` (`rankOf_inj`; the same leaf
264:   `w165958` is also the `rk_injective` field of SubstSystem — see contested leaves).
265: - `walkStatement` (`w830890`, M11462): for all `a k` with `k ≤ a*a`, there are shifts
266:   `g : Fin (2 * 4^a) → Cube k` and constants `m C` such that for every finite type `J` and
267:   locations `loc : J → Cube k`, a walk `pos` (steps by `g` or staying, via `mv`) exists with
268:   a quadratic energy bound and a final-distribution bound (see the definition for the exact
269:   constants `4^a`, `1000`, `2^k`).
270: - Proof (M63675): one-step sampling on the cube (`exists_sampling_shifts`, `v027222`:
271:   from `exists_shifts_bound` in M15507, shifts approximate averages with variance
272:   `≤ 9/16 * ∑ f²`), then the abstract iteration over any fintype group
273:   (`exists_walk`, `w882565`, using `rankOf` to schedule moves), and finally
274:   `main_walk` (`v132757`) proving `walkStatement`.
275: 
276: ## Interface exported to P/
277: 
278: Q is the `autoImplicit = true` foundational layer: P files import Q modules (only 108
279: distinct P modules do so directly; the rest receive the interface transitively through
280: P hubs — see `docs/method-and-scope.md`). The exported surface most relevant downstream:
281: 
282: - Kernel/Cone: `Cone`, `subord`/`≼`, `Bundle`/`mkBundle`, `ind`, `Cube`, `walsh`,
283:   `Subadditive`, `Multiplicative`, `g`/`d`, `ν'`.
284: - Witt: `Filtration`, `wtDegLE`/`wtDegGE`, `homogenize`, `mvFiltration`/`polyFiltration`/
285:   `boundedFiltration`, `memI`/`memR`, `ev`, `trans`, `shift`, `varWitt`, `matAct`,
286:   `SubstSystem`, `rankLower`, `commT`, `isolate`/`isolateVar`/`isolateMap`, `Loc`,
287:   `GoodPoly`, `wtSeries`, and the milestones `elim`, `split`, `gen`, `exists_goodPoly`,
288:   `exists_relPrime`, `exists_H`.
289: - Metric: `between`, `MetricLike`, `isometricLine`, `distProfile`, `flat`, `Base`, `Spec`,
290:   `spec_axioms`, `cat`, `keyIneq…`, `parallelogram`, `partitionOfOne`, `matCoeff`.
291: - Perm/Comp: `dependsLE`, `cardPowLE`, `Lift`, `fiberPerms`, `fiberDecomp`, `unfold`,
292:   `sortingExists`, `Comp.encode`/`decode`/`dependsOne`, `W.F`.
293: - FinField: `Val`, `rankOf`, `walkStatement`, `main_walk`.
294: 
295: ## Contested leaves and other renamer hazards in Q
296: 
297: Leaf-keyed renaming is ambiguous for the following (full contexts in
298: `index/q_curation.md` and `maps/symbols.json` `alternatives`); a renamer must resolve by
299: full path, and the path-keyed entries in `maps/namespaces.json`/`maps/modules.json` are
300: the authority:
301: 
302: - Q-internal: `v036057` (Cone.subcone vs memR→memI), `v121055` (three contexts),
303:   `v233583`, `v376620` (three contexts), `v609327`, `w220534` (Witt baseChange def vs two
304:   lemmas), `w317477` (varWitt vs eqIndTriple), `w431753`, `w488775` (tangentCurve vs
305:   paramType), `w499190` (prefixSet vs constraintWt).
306: - Against P anchors (kept anchor-exact, Q names in `q_alternatives`):
307:   `v089970` (P `arithmeticAction` vs Q `matAct`), `v439092` (P `cone` vs Q `tangentSpace`),
308:   `v655071` (P `count` vs Q `exists_wtSeries_bound`).
309: - Structure fields are not declarations in the index; their proposed names (used above):
310:   Cone.`bound` (`w236842`, also a lemma leaf), MetricLike.`triangle` (`w881442`),
311:   MetricLike.`quadCond` (`w345583`), SubstSystem.`w_pos` (`w030100`) and
312:   `rk_injective` (`w165958`, also the rankOf injectivity lemma), Val.`fieldK` (`w674330`)
313:   and `fintypeK` (`w399631`).
314: 
315: ## Per-file map (topological order)
316: 
317: Topo layer = canonical-variant graph layer (0 = no Q-internal imports). Direct Q imports
318: are module suffixes (`M32042` means `Q.M32042`). `projects` = number of projects containing
319: the module (14 = all but project-zeros, which has only the 35-file subset; 15 = everywhere).
320: 
321: | Q module | readable module | topo | projects | direct Q imports | summary |
322: |---|---|---|---|---|---|
323: | `Q.M04127` | `Q.W.Bit` | 0 | 15 | — | W.F = ZMod 2 |
324: | `Q.M15940` | `Q.Kernel.Basic` | 0 | 15 | — | subord relation, sumOf, Cube abbrev, Walsh matrix |
325: | `Q.M19235` | `Q.Kernel.Cone` | 0 | 15 | — | Cone structure and slice/multiplicative existence lemmas |
326: | `Q.M65999` | `Q.Metric.Axioms` | 0 | 15 | — | MetricLike axioms, isometric lines, distance profiles, tangent quotient, flattening |
327: | `Q.M94296` | `Q.Witt.CoeffZero` | 0 | 14 | — | two trivial MvPolynomial coefficient lemmas in the Witt root namespace |
328: | `Q.M96161` | `Q.Metric.CoeffDecomp` | 0 | 15 | — | permanent-like matrix coefficients, H polynomials, identity decomposition |
329: | `Q.M17382` | `Q.Comp.Basic` | 1 | 15 | M04127 | Comp indicator, one-coordinate dependence, binary encoding |
330: | `Q.M32042` | `Q.Witt.Defs` | 1 | 14 | M94296 | Filtration, weights on V n = Fin n x Nat, Witt-vector defs, SubstSystem, counting series |
331: | `Q.M36501` | `Q.Witt.EliminationBound` | 1 | 14 | M94296 | one numeric bound (8 (M+1)^2) used by the elimination theorem |
332: | `Q.M38425` | `Q.Kernel.Seminorm` | 1 | 15 | M15940;M19235 | subordination lemmas, indicator, bundled kernels, Subadditive/Multiplicative seminorms |
333: | `Q.M15210` | `Q.Witt.Series` | 2 | 14 | M32042 | ENNReal geometric-series inequalities for wtSeries |
334: | `Q.M18194` | `Q.Witt.WeightDegree` | 2 | 14 | M32042 | wtDegLE/wtDegGE algebra, homogenization, mvFiltration, aeval membership |
335: | `Q.M19258` | `Q.Witt.ThetaDeriv` | 2 | 14 | M32042 | isolateVar, coefficient subalgebras, coefficientwise derivation |
336: | `Q.M29380` | `Q.Kernel.LogDist` | 2 | 15 | M38425 | triple-equality indicator, log-distance g/d and their metric properties |
337: | `Q.M49862` | `Q.Witt.SeriesKernel` | 2 | 14 | M32042 | tail series identities and a kernel-vector existence lemma |
338: | `Q.M72748` | `Q.Perm.Depends` | 2 | 15 | M38425 | dependsLE (<= A coordinates) and cardPowLE predicate families |
339: | `Q.M82482` | `Q.Comp.Decode` | 2 | 15 | M17382 | decode inverse to encode and a residue-counting bound |
340: | `Q.M90070` | `Q.Witt.GhostCoeff` | 2 | 14 | M32042 | Witt ghost-component coefficient identities |
341: | `Q.M07981` | `Q.Witt.Resultant` | 3 | 14 | M18194 | resultant bounds under Taylor shifts and Sylvester matrices |
342: | `Q.M11001` | `Q.Witt.IsolateVar` | 3 | 14 | M18194 | isolateVar/isolateMap and coefficient degree bounds |
343: | `Q.M28248` | `Q.Witt.PolyFiltration` | 3 | 14 | M18194 | polyFiltration on polynomials in X and SubstSystem consequences |
344: | `Q.M28478` | `Q.Witt.DegreeFactor` | 3 | 14 | M18194 | weighted-degree power/one lemmas and the gen/split factorizations |
345: | `Q.M31110` | `Q.Witt.WittSubring` | 3 | 14 | M18194 | coeffScale/teichmuller multiplication, graded subrings, memI closure lemmas |
346: | `Q.M38002` | `Q.Witt.LocalFiltration` | 3 | 14 | M18194 | local filtration at a point of RatFunc, Loc structure, divisibility of coefficients |
347: | `Q.M50374` | `Q.Perm.IndicatorAgree` | 3 | 15 | M72748 | indicator nonzero implies the proposition; the agreeBelow encoding predicate |
348: | `Q.M51274` | `Q.Kernel.SumOf` | 3 | 15 | M29380 | sumOf closure under sums of card-many P-elements |
349: | `Q.M56457` | `Q.Witt.ProdBounds` | 3 | 14 | M15210 | double-factorial/product bounds and wtSeries comparisons at z^(2T)=2^-1 |
350: | `Q.M56470` | `Q.Witt.DerivationMain` | 3 | 14 | M19258 | the derivation D on Witt variables: support, independence, kernel consequences |
351: | `Q.M01956` | `Q.Perm.SortingSpec` | 4 | 15 | M50374 | comparator step, sorts predicate, sorting-existence statement |
352: | `Q.M38184` | `Q.Kernel.PowTwoCast` | 4 | 15 | M51274 | one cast lemma for powers of two |
353: | `Q.M46942` | `Q.Perm.Config` | 4 | 15 | M50374 | Config record and the boundFn capacity estimates |
354: | `Q.M54146` | `Q.Witt.Elimination` | 4 | 14 | M07981;M11001;M18194;M36501 | the elim theorem: a common structured factor at lower rank |
355: | `Q.M54411` | `Q.Witt.Basis` | 4 | 14 | M31110 | Verschiebung basis Witt vectors, Z predicate, memI/memR transfers |
356: | `Q.M57844` | `Q.Witt.SeriesBounds` | 4 | 14 | M56457 | wtSeries monotonicity/nonvanishing and the exists_wtSeries_bound statement |
357: | `Q.M79276` | `Q.Kernel.Walsh` | 4 | 15 | M51274 | sign function and Walsh matrix bicharacter/orthogonality lemmas |
358: | `Q.M97701` | `Q.Witt.EvalCompat` | 4 | 14 | M31110 | ev/trans/shift/matAct compatibility under ring maps |
359: | `Q.M05996` | `Q.Perm.PermBasics` | 5 | 15 | M46942 | Lift for permutation systems, a coloring lemma, counting/Cauchy-Schwarz lemmas |
360: | `Q.M28486` | `Q.Witt.BoundedFiltration` | 5 | 14 | M54411;M97701 | boundedFiltration and memI/memR membership of variable Witt vectors |
361: | `Q.M43683` | `Q.Witt.TruncatePow` | 5 | 14 | M38002;M54411 | truncation of powers of Witt vectors |
362: | `Q.M63624` | `Q.Witt.Shift` | 5 | 14 | M56470;M90070;M97701 | shift/trans systems, homogeneousFiltration, derivOfShift, SubstSystem instance |
363: | `Q.M67946` | `Q.Kernel.IndicatorZero` | 5 | 15 | M15940;M38184 | indicator of a false proposition is 0 |
364: | `Q.M77866` | `Q.Witt.ExistsH` | 5 | 14 | M28248;M28478;M54146 | exists D/H with vanishing constant-coefficient control |
365: | `Q.M87013` | `Q.Kernel.Sort` | 5 | 15 | M01956 | comparator lists: pairList/sortList/mergeList sorting proof |
366: | `Q.M04138` | `Q.Perm.Labels` | 6 | 15 | M05996 | label/quad/triple types and their permutations for the encoding |
367: | `Q.M15507` | `Q.Kernel.WalshFourier` | 6 | 15 | M01956;M67946;M79276 | Walsh orthogonality over R, Fourier expansion, shift existence |
368: | `Q.M49307` | `Q.Kernel.Extension` | 6 | 15 | M67946 | up/push for kernels and extension of multiplicative seminorms |
369: | `Q.M63779` | `Q.Witt.PoleWeight` | 6 | 14 | M28486;M43683 | shifted pole weight and the ev membership theorem at a Loc |
370: | `Q.M85062` | `Q.Witt.Counting` | 6 | 14 | M28486;M49862;M57844 | bounded exponents, polyOf, constraint types, exists_goodPoly |
371: | `Q.M09019` | `Q.Kernel.Nu` | 7 | 15 | M01956;M15940;M49307 | nu' seminorm from subordination counts and the domination bound |
372: | `Q.M10576` | `Q.Perm.ProdPerm` | 7 | 15 | M01956;M04138 | product permutations via embeddings and a port choice function |
373: | `Q.M62093` | `Q.Witt.RenameDegree` | 7 | 14 | M28486;M63624;M63779;M77866;M85062 | descending a bounded-degree polynomial to fewer variables |
374: | `Q.M04940` | `Q.Kernel.EqLog` | 8 | 15 | M09019;M15940;M38184;M49307;M67946;M79276 | eqInd/eqLog, subset product expansions, the quadruple condition for d |
375: | `Q.M58372` | `Q.Perm.FiberDecomp` | 8 | 15 | M10576 | fiberPerms centralizer, fiberDecomp predicate, the unfold (Lift) lemma |
376: | `Q.M11302` | `Q.Kernel.Base` | 9 | 15 | M01956;M04940;M09019;M15507;M46942;M58372;M87013 | Base distances from multiplicative seminorms, closure and geodesic extension |
377: | `Q.M59716` | `Q.Metric.Spec` | 10 | 15 | M11302;M65999 | Spec = closure(Base); Spec is MetricLike; norm-like consequences |
378: | `Q.M76212` | `Q.Metric.Counting` | 11 | 15 | M59716;M96161 | levelSet cardinalities, the key inequality, parallelogram law |
379: | `Q.M64183` | `Q.Metric.Marginal` | 12 | 15 | M49307;M76212 | marginal/restrictV kernels and CAT-style inequalities for Spec |
380: | `Q.M92097` | `Q.Metric.CAT` | 13 | 15 | M17382;M58372;M64183 | exact saturation and the CAT(0)-style betweenness inequality |
381: | `Q.M96863` | `Q.FinField.Val` | 13 | 15 | M17382;M58372;M64183;M82482 | Val class packaging a finite field; opens Comp/W |
382: | `Q.M84779` | `Q.FinField.Rank` | 14 | 15 | M96863 | rankOf enumeration of a subtype and its injectivity |
383: | `Q.M11462` | `Q.FinField.WalkStatement` | 15 | 15 | M84779 | the walkStatement Prop (w830890) |
384: | `Q.M63675` | `Q.FinField.Walk` | 16 | 15 | M11462;M15507 | sampling shifts on the cube and the iterated walk bound proving walkStatement |

**Tool: read**

**Input:**
```json
{
  "path": "index/top_modules.md"
}
```

Read file index/top_modules.md, lines 1-424
1: # Top modules by in-degree
2: 
3: In-degree = number of distinct source modules importing the module in the unioned
4: module graph (`P`/`Q`/`R`/`Statements`); variant count counts distinct file variants.
5: 
6: ## Global top 100
7: 
8: | rank | module | layer | topo_layer | indegree_distinct_src | imports_from_variants | variants | projects |
9: |---|---|---|---|---|---|---|---|
10: | 1 | P.M33870 | P | 0 | 349 | 349 | 1 | 2 |
11: | 2 | R.M27649 | R | 0 | 339 | 339 | 1 | 5 |
12: | 3 | P.M35996 | P | 1 | 307 | 309 | 1 | 12 |
13: | 4 | P.M74183 | P | 47 | 214 | 273 | 2 | 15 |
14: | 5 | R.M19847 | R | 2 | 209 | 209 | 1 | 5 |
15: | 6 | R.M97060 | R | 1 | 202 | 202 | 1 | 5 |
16: | 7 | R.M29553 | R | 1 | 184 | 184 | 1 | 5 |
17: | 8 | R.M99152 | R | 3 | 181 | 181 | 1 | 5 |
18: | 9 | P.M10674 | P | 15 | 174 | 197 | 2 | 15 |
19: | 10 | R.M91027 | R | 4 | 171 | 171 | 1 | 5 |
20: | 11 | P.M88644 | P | 1 | 170 | 170 | 2 | 12 |
21: | 12 | P.M86607 | P | 27 | 169 | 169 | 1 | 1 |
22: | 13 | P.M88122 | P | 19 | 166 | 236 | 2 | 15 |
23: | 14 | P.M61363 | P | 4 | 152 | 178 | 1 | 4 |
24: | 15 | R.M25534 | R | 2 | 149 | 149 | 1 | 5 |
25: | 16 | P.M62551 | P | 62 | 133 | 167 | 2 | 15 |
26: | 17 | P.M68071 | P | 57 | 126 | 173 | 2 | 15 |
27: | 18 | P.M89658 | P | 205 | 125 | 159 | 3 | 5 |
28: | 19 | P.M08298 | P | 184 | 123 | 123 | 1 | 1 |
29: | 20 | P.M32220 | P | 3 | 123 | 123 | 1 | 1 |
30: | 21 | P.M96595 | P | 1 | 115 | 115 | 1 | 2 |
31: | 22 | P.M67785 | P | 189 | 114 | 114 | 1 | 1 |
32: | 23 | P.M48366 | P | 186 | 112 | 112 | 1 | 1 |
33: | 24 | R.M66304 | R | 0 | 112 | 112 | 1 | 5 |
34: | 25 | P.M52190 | P | 178 | 104 | 126 | 2 | 2 |
35: | 26 | P.M42796 | P | 190 | 103 | 186 | 2 | 2 |
36: | 27 | P.M89270 | P | 18 | 103 | 103 | 1 | 1 |
37: | 28 | R.M88987 | R | 4 | 103 | 103 | 1 | 5 |
38: | 29 | P.M62015 | P | 2 | 101 | 101 | 1 | 1 |
39: | 30 | P.M23067 | P | 188 | 99 | 99 | 1 | 1 |
40: | 31 | R.M61719 | R | 1 | 97 | 97 | 1 | 5 |
41: | 32 | R.M17658 | R | 1 | 95 | 95 | 1 | 5 |
42: | 33 | P.M09036 | P | 190 | 92 | 111 | 2 | 2 |
43: | 34 | P.M65371 | P | 11 | 91 | 91 | 1 | 3 |
44: | 35 | P.M28661 | P | 55 | 90 | 112 | 2 | 15 |
45: | 36 | P.M20871 | P | 1 | 86 | 86 | 1 | 2 |
46: | 37 | P.M38826 | P | 185 | 85 | 103 | 2 | 2 |
47: | 38 | P.M04769 | P | 190 | 84 | 84 | 1 | 1 |
48: | 39 | P.M91504 | P | 204 | 84 | 84 | 1 | 1 |
49: | 40 | P.M01722 | P | 53 | 83 | 128 | 2 | 15 |
50: | 41 | P.M58238 | P | 18 | 83 | 83 | 1 | 1 |
51: | 42 | P.M82316 | P | 6 | 83 | 83 | 1 | 1 |
52: | 43 | R.M92452 | R | 2 | 83 | 83 | 1 | 5 |
53: | 44 | P.M25131 | P | 186 | 81 | 151 | 2 | 2 |
54: | 45 | P.M09698 | P | 195 | 80 | 80 | 1 | 1 |
55: | 46 | P.M71440 | P | 214 | 80 | 80 | 1 | 1 |
56: | 47 | P.M24752 | P | 177 | 78 | 110 | 2 | 2 |
57: | 48 | P.M40766 | P | 200 | 78 | 102 | 2 | 5 |
58: | 49 | P.M51919 | P | 2 | 78 | 78 | 1 | 2 |
59: | 50 | P.M50030 | P | 66 | 77 | 113 | 2 | 15 |
60: | 51 | P.M89781 | P | 93 | 77 | 85 | 2 | 15 |
61: | 52 | P.M18148 | P | 11 | 77 | 77 | 1 | 1 |
62: | 53 | P.M59365 | P | 185 | 77 | 77 | 1 | 1 |
63: | 54 | P.M83051 | P | 3 | 76 | 76 | 1 | 1 |
64: | 55 | P.M98206 | P | 42 | 76 | 76 | 1 | 2 |
65: | 56 | P.M71103 | P | 18 | 74 | 104 | 2 | 15 |
66: | 57 | P.M01645 | P | 184 | 74 | 94 | 2 | 2 |
67: | 58 | P.M26091 | P | 146 | 73 | 75 | 2 | 15 |
68: | 59 | P.M05632 | P | 43 | 73 | 73 | 1 | 1 |
69: | 60 | P.M05742 | P | 197 | 73 | 73 | 1 | 1 |
70: | 61 | P.M70893 | P | 49 | 72 | 96 | 2 | 15 |
71: | 62 | P.M28137 | P | 9 | 72 | 85 | 2 | 14 |
72: | 63 | P.M51342 | P | 12 | 72 | 72 | 1 | 1 |
73: | 64 | P.M58490 | P | 44 | 72 | 72 | 1 | 1 |
74: | 65 | P.M07097 | P | 60 | 71 | 95 | 2 | 15 |
75: | 66 | P.M34407 | P | 1 | 71 | 72 | 2 | 13 |
76: | 67 | P.M38405 | P | 118 | 71 | 71 | 1 | 2 |
77: | 68 | P.M06661 | P | 191 | 70 | 70 | 1 | 1 |
78: | 69 | P.M99878 | P | 17 | 69 | 85 | 2 | 15 |
79: | 70 | P.M03106 | P | 178 | 68 | 98 | 2 | 2 |
80: | 71 | P.M03453 | P | 196 | 67 | 67 | 1 | 1 |
81: | 72 | P.M88718 | P | 0 | 67 | 67 | 1 | 1 |
82: | 73 | P.M78089 | P | 70 | 66 | 94 | 2 | 15 |
83: | 74 | P.M92805 | P | 190 | 66 | 66 | 1 | 1 |
84: | 75 | R.M98547 | R | 1 | 65 | 65 | 1 | 5 |
85: | 76 | P.M90789 | P | 179 | 64 | 84 | 2 | 2 |
86: | 77 | P.M44118 | P | 8 | 64 | 75 | 2 | 14 |
87: | 78 | P.M65867 | P | 17 | 64 | 69 | 2 | 15 |
88: | 79 | P.M65838 | P | 26 | 63 | 95 | 2 | 15 |
89: | 80 | R.M49967 | R | 8 | 63 | 63 | 1 | 5 |
90: | 81 | P.M45289 | P | 13 | 62 | 62 | 1 | 1 |
91: | 82 | P.M55327 | P | 242 | 62 | 62 | 1 | 1 |
92: | 83 | R.M17238 | R | 10 | 62 | 62 | 1 | 5 |
93: | 84 | R.M94334 | R | 6 | 62 | 62 | 1 | 5 |
94: | 85 | P.M51302 | P | 178 | 61 | 108 | 2 | 2 |
95: | 86 | P.M83199 | P | 131 | 61 | 61 | 1 | 1 |
96: | 87 | P.M52545 | P | 178 | 60 | 90 | 2 | 2 |
97: | 88 | P.M88747 | P | 59 | 60 | 87 | 2 | 15 |
98: | 89 | P.M51105 | P | 0 | 60 | 64 | 2 | 13 |
99: | 90 | P.M57893 | P | 8 | 60 | 60 | 1 | 2 |
100: | 91 | P.M94378 | P | 126 | 59 | 62 | 2 | 15 |
101: | 92 | P.M21443 | P | 175 | 59 | 60 | 2 | 15 |
102: | 93 | P.M20782 | P | 8 | 59 | 59 | 1 | 1 |
103: | 94 | P.M25666 | P | 10 | 58 | 92 | 2 | 4 |
104: | 95 | P.M27881 | P | 38 | 58 | 59 | 2 | 15 |
105: | 96 | R.M01475 | R | 3 | 58 | 58 | 1 | 5 |
106: | 97 | P.M17602 | P | 24 | 57 | 84 | 2 | 15 |
107: | 98 | P.M74246 | P | 197 | 57 | 60 | 2 | 13 |
108: | 99 | P.M00916 | P | 187 | 57 | 57 | 1 | 1 |
109: | 100 | P.M14858 | P | 5 | 57 | 57 | 1 | 1 |
110: 
111: ## Top 100 modules defining declarations under `w357961` (2268 modules)
112: 
113: | rank | module | indegree_distinct_src | imports_from_variants |
114: |---|---|---|---|
115: | 1 | P.M74183 | 214 | 273 |
116: | 2 | P.M10674 | 174 | 197 |
117: | 3 | P.M88122 | 166 | 236 |
118: | 4 | P.M62551 | 133 | 167 |
119: | 5 | P.M68071 | 126 | 173 |
120: | 6 | P.M28661 | 90 | 112 |
121: | 7 | P.M01722 | 83 | 128 |
122: | 8 | P.M50030 | 77 | 113 |
123: | 9 | P.M89781 | 77 | 85 |
124: | 10 | P.M71103 | 74 | 104 |
125: | 11 | P.M26091 | 73 | 75 |
126: | 12 | P.M70893 | 72 | 96 |
127: | 13 | P.M28137 | 72 | 85 |
128: | 14 | P.M07097 | 71 | 95 |
129: | 15 | P.M99878 | 69 | 85 |
130: | 16 | P.M78089 | 66 | 94 |
131: | 17 | P.M44118 | 64 | 75 |
132: | 18 | P.M65867 | 64 | 69 |
133: | 19 | P.M65838 | 63 | 95 |
134: | 20 | P.M88747 | 60 | 87 |
135: | 21 | P.M94378 | 59 | 62 |
136: | 22 | P.M21443 | 59 | 60 |
137: | 23 | P.M27881 | 58 | 59 |
138: | 24 | P.M17602 | 57 | 84 |
139: | 25 | P.M22305 | 56 | 59 |
140: | 26 | P.M17797 | 55 | 87 |
141: | 27 | P.M80661 | 55 | 74 |
142: | 28 | P.M14500 | 54 | 59 |
143: | 29 | P.M81211 | 54 | 59 |
144: | 30 | P.M67268 | 50 | 67 |
145: | 31 | P.M00188 | 49 | 77 |
146: | 32 | P.M81169 | 49 | 65 |
147: | 33 | P.M94734 | 47 | 59 |
148: | 34 | P.M73837 | 47 | 50 |
149: | 35 | P.M59184 | 46 | 50 |
150: | 36 | P.M69642 | 45 | 67 |
151: | 37 | P.M07387 | 45 | 66 |
152: | 38 | P.M52114 | 45 | 63 |
153: | 39 | P.M52599 | 43 | 59 |
154: | 40 | P.M94857 | 43 | 59 |
155: | 41 | P.M14974 | 41 | 51 |
156: | 42 | P.M19127 | 40 | 56 |
157: | 43 | P.M11882 | 39 | 59 |
158: | 44 | P.M13756 | 39 | 51 |
159: | 45 | P.M45441 | 38 | 65 |
160: | 46 | P.M26432 | 38 | 64 |
161: | 47 | P.M87874 | 38 | 57 |
162: | 48 | P.M58801 | 38 | 49 |
163: | 49 | P.M19347 | 38 | 44 |
164: | 50 | P.M59505 | 37 | 42 |
165: | 51 | P.M77897 | 36 | 67 |
166: | 52 | P.M60539 | 35 | 60 |
167: | 53 | P.M84161 | 35 | 54 |
168: | 54 | P.M72875 | 32 | 47 |
169: | 55 | P.M30734 | 32 | 44 |
170: | 56 | P.M12300 | 31 | 47 |
171: | 57 | P.M31879 | 31 | 36 |
172: | 58 | P.M50779 | 30 | 49 |
173: | 59 | P.M80787 | 30 | 46 |
174: | 60 | P.M86677 | 29 | 38 |
175: | 61 | P.M98400 | 29 | 36 |
176: | 62 | P.M54562 | 28 | 42 |
177: | 63 | P.M12953 | 27 | 50 |
178: | 64 | P.M75980 | 27 | 41 |
179: | 65 | P.M96269 | 27 | 34 |
180: | 66 | P.M49789 | 27 | 27 |
181: | 67 | P.M36795 | 26 | 38 |
182: | 68 | P.M44795 | 26 | 36 |
183: | 69 | P.M07785 | 26 | 35 |
184: | 70 | P.M25480 | 26 | 26 |
185: | 71 | P.M69934 | 25 | 43 |
186: | 72 | P.M12605 | 25 | 37 |
187: | 73 | P.M26108 | 25 | 32 |
188: | 74 | P.M26407 | 25 | 28 |
189: | 75 | P.M81457 | 24 | 35 |
190: | 76 | P.M50574 | 24 | 30 |
191: | 77 | P.M88508 | 23 | 45 |
192: | 78 | P.M18843 | 23 | 31 |
193: | 79 | P.M04901 | 23 | 25 |
194: | 80 | P.M94311 | 23 | 25 |
195: | 81 | P.M50206 | 22 | 42 |
196: | 82 | P.M49581 | 22 | 35 |
197: | 83 | P.M81603 | 22 | 32 |
198: | 84 | P.M27058 | 22 | 31 |
199: | 85 | P.M37323 | 22 | 25 |
200: | 86 | P.M67784 | 22 | 24 |
201: | 87 | P.M19577 | 21 | 39 |
202: | 88 | P.M26028 | 21 | 34 |
203: | 89 | P.M44989 | 21 | 31 |
204: | 90 | P.M35644 | 21 | 28 |
205: | 91 | P.M92575 | 21 | 26 |
206: | 92 | P.M09622 | 20 | 25 |
207: | 93 | P.M58306 | 20 | 22 |
208: | 94 | P.M30314 | 20 | 21 |
209: | 95 | P.M11041 | 19 | 38 |
210: | 96 | P.M80197 | 19 | 33 |
211: | 97 | P.M47207 | 19 | 29 |
212: | 98 | P.M47483 | 19 | 29 |
213: | 99 | P.M51352 | 19 | 25 |
214: | 100 | P.M44585 | 19 | 22 |
215: 
216: ## Top 100 modules defining declarations under `w387988` (3215 modules)
217: 
218: | rank | module | indegree_distinct_src | imports_from_variants |
219: |---|---|---|---|
220: | 1 | P.M25666 | 58 | 92 |
221: | 2 | P.M29757 | 57 | 57 |
222: | 3 | P.M39924 | 57 | 57 |
223: | 4 | P.M99787 | 47 | 48 |
224: | 5 | P.M44924 | 47 | 47 |
225: | 6 | P.M62182 | 45 | 45 |
226: | 7 | P.M60378 | 44 | 44 |
227: | 8 | P.M48503 | 40 | 40 |
228: | 9 | P.M31420 | 37 | 37 |
229: | 10 | P.M01398 | 33 | 47 |
230: | 11 | P.M66912 | 32 | 46 |
231: | 12 | P.M09629 | 31 | 31 |
232: | 13 | P.M58766 | 31 | 31 |
233: | 14 | P.M40439 | 30 | 34 |
234: | 15 | P.M46938 | 30 | 30 |
235: | 16 | P.M95130 | 30 | 30 |
236: | 17 | P.M22568 | 29 | 39 |
237: | 18 | P.M65979 | 29 | 31 |
238: | 19 | P.M26446 | 26 | 26 |
239: | 20 | P.M45519 | 26 | 26 |
240: | 21 | P.M46548 | 26 | 26 |
241: | 22 | P.M73365 | 25 | 51 |
242: | 23 | P.M44073 | 25 | 35 |
243: | 24 | P.M47446 | 25 | 25 |
244: | 25 | P.M62941 | 24 | 24 |
245: | 26 | P.M99718 | 24 | 24 |
246: | 27 | P.M83014 | 23 | 29 |
247: | 28 | P.M15303 | 23 | 23 |
248: | 29 | P.M11172 | 22 | 22 |
249: | 30 | P.M41487 | 22 | 22 |
250: | 31 | P.M57073 | 22 | 22 |
251: | 32 | P.M78254 | 22 | 22 |
252: | 33 | P.M82260 | 22 | 22 |
253: | 34 | P.M10717 | 21 | 21 |
254: | 35 | P.M15260 | 21 | 21 |
255: | 36 | P.M20256 | 21 | 21 |
256: | 37 | P.M38282 | 21 | 21 |
257: | 38 | P.M76318 | 21 | 21 |
258: | 39 | P.M82324 | 21 | 21 |
259: | 40 | P.M62262 | 20 | 20 |
260: | 41 | P.M43155 | 19 | 23 |
261: | 42 | P.M04861 | 19 | 19 |
262: | 43 | P.M35595 | 19 | 19 |
263: | 44 | P.M37235 | 19 | 19 |
264: | 45 | P.M59692 | 19 | 19 |
265: | 46 | P.M71365 | 19 | 19 |
266: | 47 | P.M73293 | 19 | 19 |
267: | 48 | P.M88671 | 19 | 19 |
268: | 49 | P.M22359 | 18 | 19 |
269: | 50 | P.M15497 | 18 | 18 |
270: | 51 | P.M61311 | 18 | 18 |
271: | 52 | P.M78551 | 18 | 18 |
272: | 53 | P.M61091 | 17 | 40 |
273: | 54 | P.M22951 | 17 | 19 |
274: | 55 | P.M16620 | 17 | 17 |
275: | 56 | P.M38247 | 17 | 17 |
276: | 57 | P.M45620 | 17 | 17 |
277: | 58 | P.M49856 | 17 | 17 |
278: | 59 | P.M53852 | 17 | 17 |
279: | 60 | P.M61903 | 17 | 17 |
280: | 61 | P.M68782 | 17 | 17 |
281: | 62 | P.M95141 | 17 | 17 |
282: | 63 | P.M88599 | 16 | 30 |
283: | 64 | P.M15122 | 16 | 16 |
284: | 65 | P.M33429 | 16 | 16 |
285: | 66 | P.M40494 | 16 | 16 |
286: | 67 | P.M53349 | 16 | 16 |
287: | 68 | P.M60503 | 16 | 16 |
288: | 69 | P.M77372 | 16 | 16 |
289: | 70 | P.M77800 | 16 | 16 |
290: | 71 | P.M94570 | 16 | 16 |
291: | 72 | P.M96793 | 16 | 16 |
292: | 73 | P.M72242 | 15 | 16 |
293: | 74 | P.M10332 | 15 | 15 |
294: | 75 | P.M77324 | 15 | 15 |
295: | 76 | P.M29589 | 14 | 32 |
296: | 77 | P.M76427 | 14 | 22 |
297: | 78 | P.M43764 | 14 | 15 |
298: | 79 | P.M01572 | 14 | 14 |
299: | 80 | P.M29212 | 14 | 14 |
300: | 81 | P.M37826 | 14 | 14 |
301: | 82 | P.M49231 | 14 | 14 |
302: | 83 | P.M52356 | 14 | 14 |
303: | 84 | P.M53530 | 14 | 14 |
304: | 85 | P.M54019 | 14 | 14 |
305: | 86 | P.M61491 | 14 | 14 |
306: | 87 | P.M64160 | 14 | 14 |
307: | 88 | P.M66928 | 14 | 14 |
308: | 89 | P.M98314 | 14 | 14 |
309: | 90 | P.M14444 | 13 | 19 |
310: | 91 | P.M94702 | 13 | 15 |
311: | 92 | P.M18343 | 13 | 13 |
312: | 93 | P.M22064 | 13 | 13 |
313: | 94 | P.M59607 | 13 | 13 |
314: | 95 | P.M64584 | 13 | 13 |
315: | 96 | P.M73945 | 13 | 13 |
316: | 97 | P.M74365 | 13 | 13 |
317: | 98 | P.M19468 | 12 | 17 |
318: | 99 | P.M46447 | 12 | 15 |
319: | 100 | P.M24373 | 12 | 12 |
320: 
321: ## Top 100 modules defining declarations under `w439130` (13561 modules)
322: 
323: | rank | module | indegree_distinct_src | imports_from_variants |
324: |---|---|---|---|
325: | 1 | P.M35996 | 307 | 309 |
326: | 2 | P.M88644 | 170 | 170 |
327: | 3 | P.M61363 | 152 | 178 |
328: | 4 | P.M89658 | 125 | 159 |
329: | 5 | P.M32220 | 123 | 123 |
330: | 6 | P.M65371 | 91 | 91 |
331: | 7 | P.M58238 | 83 | 83 |
332: | 8 | P.M82316 | 83 | 83 |
333: | 9 | P.M40766 | 78 | 102 |
334: | 10 | P.M83051 | 76 | 76 |
335: | 11 | P.M51342 | 72 | 72 |
336: | 12 | P.M34407 | 71 | 72 |
337: | 13 | P.M38405 | 71 | 71 |
338: | 14 | P.M88718 | 67 | 67 |
339: | 15 | P.M83199 | 61 | 61 |
340: | 16 | P.M51105 | 60 | 64 |
341: | 17 | P.M74246 | 57 | 60 |
342: | 18 | P.M14858 | 57 | 57 |
343: | 19 | P.M70914 | 56 | 56 |
344: | 20 | P.M06258 | 55 | 56 |
345: | 21 | P.M40020 | 55 | 55 |
346: | 22 | P.M66878 | 55 | 55 |
347: | 23 | P.M13587 | 54 | 54 |
348: | 24 | P.M44677 | 53 | 53 |
349: | 25 | P.M96740 | 53 | 53 |
350: | 26 | P.M83913 | 52 | 52 |
351: | 27 | P.M62924 | 47 | 47 |
352: | 28 | P.M53833 | 46 | 46 |
353: | 29 | P.M54676 | 46 | 46 |
354: | 30 | P.M56140 | 45 | 45 |
355: | 31 | P.M62789 | 45 | 45 |
356: | 32 | P.M65572 | 45 | 45 |
357: | 33 | P.M86228 | 45 | 45 |
358: | 34 | P.M91745 | 45 | 45 |
359: | 35 | P.M34581 | 44 | 48 |
360: | 36 | P.M31453 | 44 | 44 |
361: | 37 | P.M90629 | 44 | 44 |
362: | 38 | P.M43019 | 42 | 42 |
363: | 39 | P.M45309 | 42 | 42 |
364: | 40 | P.M98322 | 41 | 50 |
365: | 41 | P.M25476 | 41 | 41 |
366: | 42 | P.M26430 | 41 | 41 |
367: | 43 | P.M50120 | 41 | 41 |
368: | 44 | P.M96061 | 41 | 41 |
369: | 45 | P.M17190 | 40 | 40 |
370: | 46 | P.M66245 | 40 | 40 |
371: | 47 | P.M85140 | 40 | 40 |
372: | 48 | P.M35447 | 39 | 39 |
373: | 49 | P.M48802 | 39 | 39 |
374: | 50 | P.M50171 | 38 | 77 |
375: | 51 | P.M03498 | 38 | 38 |
376: | 52 | P.M10377 | 38 | 38 |
377: | 53 | P.M89084 | 38 | 38 |
378: | 54 | P.M81379 | 37 | 38 |
379: | 55 | P.M36082 | 37 | 37 |
380: | 56 | P.M53251 | 37 | 37 |
381: | 57 | P.M58392 | 37 | 37 |
382: | 58 | P.M04412 | 36 | 36 |
383: | 59 | P.M09808 | 36 | 36 |
384: | 60 | P.M66415 | 36 | 36 |
385: | 61 | P.M77512 | 35 | 43 |
386: | 62 | P.M25736 | 34 | 34 |
387: | 63 | P.M49711 | 34 | 34 |
388: | 64 | P.M56484 | 33 | 39 |
389: | 65 | P.M46906 | 33 | 33 |
390: | 66 | P.M55303 | 33 | 33 |
391: | 67 | P.M84505 | 33 | 33 |
392: | 68 | P.M37035 | 32 | 32 |
393: | 69 | P.M64888 | 32 | 32 |
394: | 70 | P.M73269 | 32 | 32 |
395: | 71 | P.M97681 | 32 | 32 |
396: | 72 | P.M06503 | 31 | 31 |
397: | 73 | P.M24923 | 31 | 31 |
398: | 74 | P.M48751 | 31 | 31 |
399: | 75 | P.M53953 | 31 | 31 |
400: | 76 | P.M73250 | 31 | 31 |
401: | 77 | P.M74285 | 30 | 52 |
402: | 78 | P.M05499 | 30 | 30 |
403: | 79 | P.M40265 | 30 | 30 |
404: | 80 | P.M23309 | 29 | 36 |
405: | 81 | P.M03869 | 29 | 29 |
406: | 82 | P.M91589 | 29 | 29 |
407: | 83 | P.M36312 | 28 | 32 |
408: | 84 | P.M04309 | 28 | 28 |
409: | 85 | P.M30886 | 28 | 28 |
410: | 86 | P.M39371 | 28 | 28 |
411: | 87 | P.M60413 | 28 | 28 |
412: | 88 | P.M67198 | 28 | 28 |
413: | 89 | P.M72197 | 28 | 28 |
414: | 90 | P.M98778 | 27 | 34 |
415: | 91 | P.M85888 | 27 | 33 |
416: | 92 | P.M15797 | 27 | 27 |
417: | 93 | P.M36065 | 27 | 27 |
418: | 94 | P.M83746 | 27 | 27 |
419: | 95 | P.M97857 | 27 | 27 |
420: | 96 | P.M11548 | 26 | 26 |
421: | 97 | P.M30599 | 26 | 26 |
422: | 98 | P.M69025 | 26 | 26 |
423: | 99 | P.M69287 | 26 | 26 |
424: | 100 | P.M90199 | 26 | 26 |

---

## Assistant

_Thinking:_



**Tool: read**

**Input:**
```json
{
  "path": "tools"
}
```

Read directory tools, entries 1-5
__pycache__/
build_index.py
curate_q.py
extract_anchors.py
q_names.py

**Tool: read**

**Input:**
```json
{
  "path": "maps"
}
```

Read directory maps, entries 1-3
modules.json
namespaces.json
symbols.json

**Tool: read**

**Input:**
```json
{
  "path": "index"
}
```

Read directory index, entries 1-11
anchors_summary.md
anchors.json
namespace_hierarchy.md
q_curation.md
q_modules.tsv
q_signatures.txt
repo.sqlite
statement_dependencies.md
statement_dependencies.tsv
summary.md
top_modules.md

**Tool: read**

**Input:**
```json
{
  "path": "tools/curate_q.py"
}
```

Read file tools/curate_q.py, lines 1-282
1: #!/usr/bin/env python3
2: """Apply the hand-curated Q/ names from tools/q_names.py to maps/*.json.
3: 
4: Reads canonical-variant Q declarations from index/repo.sqlite, proposes a
5: readable leaf name for every obfuscated-leaf declaration, groups by leaf
6: (flagging contested leaves whose proposed name differs by namespace), checks
7: full-name collisions, and merges into maps/namespaces.json, maps/symbols.json
8: and maps/modules.json without overwriting anchor-exact or manually curated
9: entries.  Writes index/q_curation.md.  Exits nonzero on missing names or
10: collisions.
11: """
12: from __future__ import annotations
13: 
14: import json
15: import re
16: import sqlite3
17: import sys
18: from collections import Counter, defaultdict
19: from pathlib import Path
20: 
21: sys.path.insert(0, str(Path(__file__).resolve().parent))
22: from q_names import FULL_NAMES, LEAF_NAMES, MODULE_NAMES, NAMESPACE_NAMES  # noqa: E402
23: 
24: ROOT = Path(__file__).resolve().parent.parent
25: INDEX = ROOT / "index"
26: MAPS = ROOT / "maps"
27: DB_PATH = INDEX / "repo.sqlite"
28: OBF_RE = re.compile(r"[vw]\d{6}")
29: 
30: 
31: def load_json(path: Path) -> dict:
32:     return json.loads(path.read_text()) if path.exists() else {}
33: 
34: 
35: def dump_json(path: Path, obj) -> None:
36:     path.write_text(json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False) + "\n")
37: 
38: 
39: def main() -> int:
40:     if not DB_PATH.exists():
41:         print("error: index/repo.sqlite missing; run tools/build_index.py first", file=sys.stderr)
42:         return 1
43:     con = sqlite3.connect(DB_PATH)
44:     qmodules = {}
45:     for module, relpath, nvar, pmask, csha, topo in con.execute(
46:         "SELECT module, relpath, n_variants, project_mask, canonical_sha, topo_layer FROM modules WHERE layer='Q'"
47:     ):
48:         qmodules[module] = {"relpath": relpath, "n_variants": nvar, "project_mask": pmask,
49:                             "canonical_sha": csha, "topo_layer": topo}
50:     decls = []
51:     for module, info in sorted(qmodules.items()):
52:         # All content variants (majority projects and the alternate
53:         # project-zilber-pink/project-zeros texts), so alt-only private
54:         # helpers are named too.
55:         shas = [r[0] for r in con.execute(
56:             "SELECT DISTINCT defined_in_sha256 FROM declarations WHERE defined_in_relpath=?",
57:             (info["relpath"],))]
58:         for sha in shas:
59:             for row in con.execute(
60:                 "SELECT full_name, decl_name, base_name, kind, enclosing_namespace, line_no, signature "
61:                 "FROM declarations WHERE defined_in_relpath=? AND defined_in_sha256=? ORDER BY line_no",
62:                 (info["relpath"], sha),
63:             ):
64:                 decls.append({"module": module, "relpath": info["relpath"], "sha": sha[:8], **dict(
65:                     zip(["full_name", "decl_name", "base_name", "kind", "enclosing_namespace", "line_no", "signature"], row))})
66:     con.close()
67:     print(f"all-variant Q declarations: {len(decls)} across {len(qmodules)} modules")
68: 
69:     leaf_table = {k: v for k, v in LEAF_NAMES.items() if "PLACEHOLDER" not in k}
70:     missing = []
71:     unused_full = set(FULL_NAMES)
72:     by_leaf: dict[str, list[dict]] = defaultdict(list)
73:     readable_leaf_decls = []
74:     proposed_full: dict[str, str] = {}   # obf full -> readable full (for collision check)
75:     ns_readable = {k: v[0] for k, v in NAMESPACE_NAMES.items()}
76:     for d in decls:
77:         leaf = d["base_name"]
78:         enc = d["enclosing_namespace"]
79:         rns = ns_readable.get(enc, enc)  # fallback: obfuscated ns (flagged below via ns coverage)
80:         if OBF_RE.fullmatch(leaf or ""):
81:             if d["full_name"] in FULL_NAMES:
82:                 name, conf = FULL_NAMES[d["full_name"]]
83:                 unused_full.discard(d["full_name"])
84:             elif leaf in leaf_table:
85:                 name, conf, _note = leaf_table[leaf]
86:             else:
87:                 missing.append(d)
88:                 continue
89:             d = {**d, "proposed": name, "proposed_conf": conf}
90:             by_leaf[leaf].append(d)
91:             parts = d["decl_name"].split(".")
92:             parts[-1] = name
93:             readable_decl = ".".join(parts)
94:             proposed_full[d["full_name"]] = f"{rns}.{readable_decl}" if rns else readable_decl
95:         else:
96:             readable_leaf_decls.append(d)
97:             parts = d["decl_name"].split(".")
98:             readable_decl = d["decl_name"]
99:             proposed_full[d["full_name"]] = f"{rns}.{readable_decl}" if rns else readable_decl
100:     if missing:
101:         print(f"\nMISSING names for {len(missing)} declarations:")
102:         for d in missing:
103:             print(f"  {d['module']} {d['relpath']}:{d['line_no']} {d['kind']} {d['full_name']}")
104:     if unused_full:
105:         print(f"\nWARNING unused FULL_NAMES overrides ({len(unused_full)}): {sorted(unused_full)}")
106: 
107:     # collisions on proposed readable full names
108:     rev: dict[str, list[str]] = defaultdict(list)
109:     for obf_full, read_full in proposed_full.items():
110:         rev[read_full].append(obf_full)
111:     collisions = {k: sorted(v) for k, v in rev.items() if len(v) > 1}
112:     if collisions:
113:         print(f"\nCOLLISIONS ({len(collisions)}):")
114:         for k in sorted(collisions):
115:             print(f"  {k} <= {collisions[k]}")
116: 
117:     # namespace coverage
118:     all_ns = set()
119:     for d in decls:
120:         enc = d["enclosing_namespace"]
121:         if enc:
122:             parts = enc.split(".")
123:             for i in range(1, len(parts) + 1):
124:                 all_ns.add(".".join(parts[:i]))
125:     ns_missing = sorted(n for n in all_ns if n not in NAMESPACE_NAMES)
126:     if ns_missing:
127:         print(f"\nMISSING namespace names: {ns_missing}")
128: 
129:     # modules coverage
130:     mod_missing = sorted(set(qmodules) - set(MODULE_NAMES))
131:     mod_extra = sorted(set(MODULE_NAMES) - set(qmodules))
132:     if mod_missing or mod_extra:
133:         print(f"\nMODULE coverage: missing={mod_missing} extra={mod_extra}")
134: 
135:     # ---- merge symbols ----
136:     symbols = load_json(MAPS / "symbols.json")
137:     anchor_conflicts = []
138:     contested = {}
139:     for leaf in sorted(by_leaf):
140:         ds = by_leaf[leaf]
141:         proposals = Counter(d["proposed"] for d in ds)
142:         is_contested = len(proposals) > 1
143:         if is_contested:
144:             contested[leaf] = {p: sorted({d["full_name"] for d in ds if d["proposed"] == p}) for p in proposals}
145:         primary_name = proposals.most_common(1)[0][0]
146:         kinds = Counter(d["kind"] for d in ds)
147:         ns_counter = Counter(d["enclosing_namespace"] for d in ds)
148:         primary_ns = ns_counter.most_common(1)[0][0]
149:         confs = Counter(d["proposed_conf"] for d in ds if d["proposed"] == primary_name)
150:         confidence = confs.most_common(1)[0][0] if confs else "medium"
151:         if is_contested:
152:             confidence = "medium"
153:         ctx_lines = []
154:         seen_full = set()
155:         for d in sorted(ds, key=lambda x: (x["full_name"], x["module"])):
156:             if d["full_name"] in seen_full:
157:                 continue
158:             seen_full.add(d["full_name"])
159:             ctx_lines.append(
160:                 f"{d['full_name']} ({d['kind']}, {d['module']}, {d['relpath']}:{d['line_no']}) -> {d['proposed']}"
161:             )
162:         entry = {
163:             "name": primary_name,
164:             "kind": kinds.most_common(1)[0][0],
165:             "kinds": sorted(kinds),
166:             "namespace": primary_ns,
167:             "namespaces": sorted(ns_counter),
168:             "defined_in": sorted({d["relpath"] for d in ds})[0],
169:             "defined_in_relpaths": sorted({d["relpath"] for d in ds}),
170:             "defined_in_modules": sorted({d["module"] for d in ds}),
171:             "confidence": confidence,
172:             "source": "file",
173:             "notes": "Q curated name from definition/statement (tools/q_names.py). Contexts: " + "; ".join(ctx_lines[:12]),
174:         }
175:         if is_contested:
176:             entry["alternatives"] = sorted(proposals)
177:             entry["notes"] += " CONTESTED leaf: proposed name differs by namespace; use the full-path context."
178:         existing = symbols.get(leaf)
179:         if existing and existing.get("source") == "anchor" and existing.get("confidence") == "exact":
180:             if existing.get("name") != primary_name or is_contested:
181:                 anchor_conflicts.append(
182:                     f"{leaf}: anchor name {existing.get('name')!r} vs Q proposal {primary_name!r} (contested={is_contested}); kept anchor"
183:                 )
184:                 existing = dict(existing)
185:                 existing["q_alternatives"] = {d["full_name"]: d["proposed"] for d in ds}
186:                 symbols[leaf] = existing
187:             continue
188:         if existing and existing.get("source") not in ("anchor", "seed", "file", None):
189:             anchor_conflicts.append(f"{leaf}: kept curated {existing.get('name')!r} over Q proposal {primary_name!r}")
190:             continue
191:         symbols[leaf] = entry
192: 
193:     # ---- merge namespaces ----
194:     namespaces = load_json(MAPS / "namespaces.json")
195:     for path in sorted(NAMESPACE_NAMES):
196:         readable, conf = NAMESPACE_NAMES[path]
197:         existing = namespaces.get(path)
198:         if existing and existing.get("source") not in ("anchor", "seed", "file", None):
199:             anchor_conflicts.append(f"namespace {path}: kept curated {existing.get('name')!r}")
200:             continue
201:         if existing and existing.get("source") == "anchor" and existing.get("confidence") == "exact":
202:             if existing.get("name") != readable:
203:                 anchor_conflicts.append(
204:                     f"namespace {path}: anchor {existing.get('name')!r} vs Q proposal {readable!r}; kept anchor"
205:                 )
206:             continue
207:         namespaces[path] = {
208:             "name": readable,
209:             "confidence": conf,
210:             "source": "file",
211:             "notes": "Q namespace; readable path is descriptive/invented unless the source segment was already readable (Comp, W, M).",
212:         }
213: 
214:     # ---- merge modules ----
215:     modules_map = load_json(MAPS / "modules.json")
216:     for module in sorted(set(qmodules) & set(MODULE_NAMES)):
217:         existing = modules_map.get(module)
218:         if existing and existing.get("source") not in ("file", None):
219:             anchor_conflicts.append(f"module {module}: kept curated entry")
220:             continue
221:         path, summary, conf = MODULE_NAMES[module]
222:         info = qmodules[module]
223:         modules_map[module] = {
224:             "path": path,
225:             "summary": summary,
226:             "confidence": conf,
227:             "source": "file",
228:             "relpath": info["relpath"],
229:             "topo_layer": info["topo_layer"],
230:             "variants": info["n_variants"],
231:             "projects": bin(info["project_mask"]).count("1"),
232:         }
233: 
234:     dump_json(MAPS / "symbols.json", symbols)
235:     dump_json(MAPS / "namespaces.json", namespaces)
236:     dump_json(MAPS / "modules.json", modules_map)
237: 
238:     lines = [
239:         "# Q curation report",
240:         "",
241:         f"Generated by `tools/curate_q.py` from `tools/q_names.py` (hand-curated, source=file).",
242:         "",
243:         f"- Q declarations across all content variants: {len(decls)}",
244:         f"- Obfuscated-leaf declarations named: {sum(len(v) for v in by_leaf.values())} ({len(by_leaf)} distinct leaves)",
245:         f"- Readable-leaf declarations (name already in source): {len(readable_leaf_decls)}",
246:         f"- Missing names: {len(missing)}",
247:         f"- Full-name collisions: {len(collisions)}",
248:         f"- Contested leaves (name differs by namespace): {len(contested)}",
249:         f"- Namespace coverage missing: {ns_missing if ns_missing else 'none'}",
250:         f"- Module coverage missing: {mod_missing if mod_missing else 'none'}; extra: {mod_extra if mod_extra else 'none'}",
251:         "",
252:         "## Contested leaves",
253:         "",
254:     ]
255:     if contested:
256:         for leaf in sorted(contested):
257:             lines.append(f"- `{leaf}`: {contested[leaf]}")
258:     else:
259:         lines.append("- none")
260:     lines += ["", "## Anchor/curated conflicts kept (not overwritten)", ""]
261:     if anchor_conflicts:
262:         lines += [f"- {c}" for c in anchor_conflicts]
263:     else:
264:         lines.append("- none")
265:     if missing:
266:         lines += ["", "## Missing declarations", ""]
267:         lines += [f"- {d['module']} {d['relpath']}:{d['line_no']} {d['kind']} {d['full_name']}" for d in missing]
268:     if collisions:
269:         lines += ["", "## Collisions", ""]
270:         lines += [f"- `{k}` <= {collisions[k]}" for k in sorted(collisions)]
271:     (INDEX / "q_curation.md").write_text("\n".join(lines) + "\n")
272:     print(f"wrote maps (symbols {len(symbols)}, namespaces {len(namespaces)}, modules {len(modules_map)}); "
273:           f"contested={len(contested)} anchor_conflicts={len(anchor_conflicts)}")
274:     for c in anchor_conflicts:
275:         print(f"  kept: {c}")
276:     ok = not missing and not collisions and not ns_missing and not mod_missing and not mod_extra
277:     print("OK" if ok else "FAILED checks (see above / index/q_curation.md)")
278:     return 0 if ok else 1
279: 
280: 
281: if __name__ == "__main__":
282:     sys.exit(main())

**Tool: read**

**Input:**
```json
{
  "path": "tools/build_index.py"
}
```

Read file tools/build_index.py, lines 1-655
1: #!/usr/bin/env python3
2: """Build index/repo.sqlite and structural reports from Arithmetic/.
3: 
4: Read-only with respect to Arithmetic/.  Deduplicates file contents by
5: (relpath, sha256), parses imports / declarations / namespace scopes from one
6: representative of each distinct variant, and emits:
7: 
8:   index/repo.sqlite
9:   index/summary.md
10:   index/top_modules.md
11:   index/namespace_hierarchy.md
12:   index/statement_dependencies.md
13:   index/statement_dependencies.tsv
14:   index/q_modules.tsv
15: 
16: Parser limits (documented, not hidden): declaration headers are recovered by a
17: line-oriented regex, signatures are truncated at the first ':=' and capped at
18: 12 lines / 700 chars.  Declarations preceded on the same line by an attribute
19: are handled for single-line attributes only.  This is an index, not a Lean
20: elaborator substitute.
21: """
22: from __future__ import annotations
23: 
24: import hashlib
25: import re
26: import sqlite3
27: import sys
28: import time
29: from concurrent.futures import ThreadPoolExecutor
30: from datetime import datetime, timezone
31: from pathlib import Path
32: 
33: ROOT = Path(__file__).resolve().parent.parent
34: ARITH = ROOT / "Arithmetic"
35: INDEX = ROOT / "index"
36: DB_PATH = INDEX / "repo.sqlite"
37: 
38: OBF_RE = re.compile(r"\b[vw]\d{6}\b")
39: IMPORT_RE = re.compile(
40:     r"^[ \t]*(?:public[ \t]+|private[ \t]+)?import[ \t]+([A-Za-z0-9_.]+)", re.M
41: )
42: COMMAND_RE = re.compile(
43:     r"^[ \t]*(?:@\[[^\]\n]*\][ \t]*)?"
44:     r"(?:(?:public|private|protected|noncomputable|partial|unsafe|irreducible)[ \t]+)*"
45:     r"(namespace|section|end|def|abbrev|structure|class|inductive|theorem|lemma|instance)\b"
46:     r"[ \t]*([^\s({:\[]+)?",
47:     re.M,
48: )
49: DECL_KINDS = {"def", "abbrev", "structure", "class", "inductive", "theorem", "lemma", "instance"}
50: 
51: 
52: def layer_of_module(module: str) -> str:
53:     head = module.split(".", 1)[0]
54:     if head in ("P", "Q", "R", "Statements"):
55:         return head
56:     return "root" if "." not in module else "external"
57: 
58: 
59: def popcount(x: int) -> int:
60:     return bin(x).count("1")
61: 
62: 
63: def hash_file(path: Path):
64:     data = path.read_bytes()
65:     return hashlib.sha256(data).hexdigest(), len(data)
66: 
67: 
68: def signature_for(lines: list[str], start_idx: int) -> str:
69:     parts: list[str] = []
70:     for j in range(start_idx, min(len(lines), start_idx + 12)):
71:         line = lines[j]
72:         if j > start_idx:
73:             stripped = line.strip()
74:             if not stripped or stripped.startswith("|") or stripped == "where":
75:                 break
76:             if COMMAND_RE.match(line):
77:                 break
78:         cut = line.find(":=")
79:         if cut >= 0:
80:             if line[:cut].strip():
81:                 parts.append(line[:cut])
82:             break
83:         parts.append(line)
84:     sig = " ".join(" ".join(parts).split())
85:     return sig[:700]
86: 
87: 
88: def parse_variant(text: str):
89:     """Return (imports, decls, namespace_paths_seen, refs_counter)."""
90:     imports = IMPORT_RE.findall(text)
91:     lines = text.splitlines()
92:     # byte-free line offsets for match -> line number via cumulative lengths
93:     # (matches carry start offsets into `text`; compute line index by bisect
94:     # over line start offsets in characters)
95:     offsets = []
96:     pos = 0
97:     for ln in text.splitlines(True):
98:         offsets.append(pos)
99:         pos += len(ln)
100:     import bisect
101: 
102:     decls = []
103:     ns_seen: set[str] = set()
104:     stack: list[tuple[str, str]] = []  # (kind, name); name may be dotted or ''
105: 
106:     def enclosing() -> str:
107:         return ".".join(n for k, n in stack if k == "namespace" and n)
108: 
109:     for m in COMMAND_RE.finditer(text):
110:         kw = m.group(1)
111:         name = (m.group(2) or "").rstrip(".")
112:         line_idx = bisect.bisect_right(offsets, m.start()) - 1
113:         if kw == "namespace":
114:             if not name:
115:                 continue
116:             stack.append(("namespace", name))
117:             ns_seen.add(enclosing())
118:         elif kw == "section":
119:             stack.append(("section", name))
120:         elif kw == "end":
121:             if name:
122:                 # pop up to and including nearest matching scope
123:                 for i in range(len(stack) - 1, -1, -1):
124:                     if stack[i][1] == name:
125:                         del stack[i:]
126:                         break
127:                 else:
128:                     if stack:
129:                         stack.pop()
130:             elif stack:
131:                 stack.pop()
132:         elif kw in DECL_KINDS:
133:             if not name or not (name[0].isalpha() or name[0] == "_"):
134:                 continue
135:             decl_name = name
136:             enc = enclosing()
137:             full = f"{enc}.{decl_name}" if enc else decl_name
138:             decls.append(
139:                 {
140:                     "full_name": full,
141:                     "decl_name": decl_name,
142:                     "base_name": decl_name.split(".")[-1],
143:                     "kind": kw,
144:                     "enclosing_namespace": enc,
145:                     "line_no": line_idx + 1,
146:                     "signature": signature_for(lines, line_idx),
147:                 }
148:             )
149:             if enc:
150:                 parts = enc.split(".")
151:                 for i in range(1, len(parts) + 1):
152:                     ns_seen.add(".".join(parts[:i]))
153:     from collections import Counter
154: 
155:     refs = Counter(OBF_RE.findall(text))
156:     return imports, decls, ns_seen, refs
157: 
158: 
159: def main() -> int:
160:     t0 = time.time()
161:     INDEX.mkdir(parents=True, exist_ok=True)
162:     projects = sorted(p.name for p in ARITH.iterdir() if p.is_dir() and (p / "src").is_dir())
163:     proj_idx = {p: i for i, p in enumerate(projects)}
164:     print(f"projects ({len(projects)}): {', '.join(projects)}", flush=True)
165: 
166:     instances = []  # (project, relpath, module, path)
167:     for proj in projects:
168:         src = ARITH / proj / "src"
169:         for path in sorted(src.rglob("*.lean")):
170:             relpath = str(path.relative_to(src)).replace(os_sep(), "/")
171:             module = relpath[: -len(".lean")].replace("/", ".")
172:             instances.append((proj, relpath, module, path))
173:     print(f"file instances: {len(instances)}", flush=True)
174: 
175:     paths = [t[3] for t in instances]
176:     with ThreadPoolExecutor(max_workers=32) as ex:
177:         hashes = list(ex.map(hash_file, paths))
178:     print(f"hashed in {time.time()-t0:.1f}s", flush=True)
179: 
180:     # contents + variants aggregation
181:     contents: dict[str, dict] = {}
182:     variants: dict[tuple[str, str], dict] = {}
183:     files_rows = []
184:     for (proj, relpath, module, _path), (sha, size) in zip(instances, hashes):
185:         bit = 1 << proj_idx[proj]
186:         files_rows.append((proj, relpath, module, sha, size))
187:         c = contents.setdefault(
188:             sha,
189:             {
190:                 "size": size,
191:                 "relpaths": set(),
192:                 "n_instances": 0,
193:                 "project_mask": 0,
194:                 "canonical_relpath": relpath,
195:                 "canonical_project": proj,
196:             },
197:         )
198:         c["relpaths"].add(relpath)
199:         c["n_instances"] += 1
200:         c["project_mask"] |= bit
201:         if (relpath, proj) < (c["canonical_relpath"], c["canonical_project"]):
202:             c["canonical_relpath"], c["canonical_project"] = relpath, proj
203:         v = variants.setdefault(
204:             (relpath, sha),
205:             {
206:                 "module": module,
207:                 "size": size,
208:                 "n_instances": 0,
209:                 "project_mask": 0,
210:                 "rep_path": ARITH / proj / "src" / relpath,
211:                 "rep_project": proj,
212:             },
213:         )
214:         v["n_instances"] += 1
215:         v["project_mask"] |= bit
216:         if proj < v["rep_project"]:
217:             v["rep_project"], v["rep_path"] = proj, ARITH / proj / "src" / relpath
218:     print(
219:         f"unique contents: {len(contents)}  variants(relpath,sha): {len(variants)}  "
220:         f"unique relpaths: {len({r for r, _ in variants})}",
221:         flush=True,
222:     )
223: 
224:     # parse one representative per variant
225:     imports_rows = []
226:     decl_rows = []
227:     ns_summary: dict[str, dict] = {}
228:     symbol_refs: dict[str, dict] = {}
229:     decl_count_by_root: dict[str, int] = {}
230:     modules_defining_root: dict[str, set[str]] = {}
231:     variant_keys = sorted(variants.keys())
232:     for vi, (relpath, sha) in enumerate(variant_keys):
233:         v = variants[(relpath, sha)]
234:         text = v["rep_path"].read_text(errors="replace")
235:         imports, decls, ns_seen, refs = parse_variant(text)
236:         for dst in imports:
237:             imports_rows.append((relpath, sha, v["module"], dst, layer_of_module(dst)))
238:         for d in decls:
239:             decl_rows.append(
240:                 (
241:                     d["full_name"],
242:                     d["decl_name"],
243:                     d["base_name"],
244:                     d["kind"],
245:                     d["enclosing_namespace"],
246:                     relpath,
247:                     sha,
248:                     v["module"],
249:                     d["line_no"],
250:                     d["signature"],
251:                 )
252:             )
253:             root = d["enclosing_namespace"].split(".", 1)[0] if d["enclosing_namespace"] else "(root)"
254:             decl_count_by_root[root] = decl_count_by_root.get(root, 0) + 1
255:             modules_defining_root.setdefault(root, set()).add(v["module"])
256:         for ns in ns_seen:
257:             s = ns_summary.setdefault(
258:                 ns,
259:                 {
260:                     "parent": ".".join(ns.split(".")[:-1]),
261:                     "depth": ns.count(".") + 1,
262:                     "variant_count": 0,
263:                     "instance_count": 0,
264:                     "project_mask": 0,
265:                     "example_relpath": relpath,
266:                 },
267:             )
268:             s["variant_count"] += 1
269:             s["instance_count"] += v["n_instances"]
270:             s["project_mask"] |= v["project_mask"]
271:             if relpath < s["example_relpath"]:
272:                 s["example_relpath"] = relpath
273:         for sym, cnt in refs.items():
274:             r = symbol_refs.setdefault(
275:                 sym,
276:                 {
277:                     "refs_variants": 0,
278:                     "refs_instances": 0,
279:                     "variant_count": 0,
280:                     "project_mask": 0,
281:                     "example_relpath": relpath,
282:                 },
283:             )
284:             r["refs_variants"] += cnt
285:             r["refs_instances"] += cnt * v["n_instances"]
286:             r["variant_count"] += 1
287:             r["project_mask"] |= v["project_mask"]
288:             if relpath < r["example_relpath"]:
289:                 r["example_relpath"] = relpath
290:         if (vi + 1) % 10000 == 0:
291:             print(f"  parsed {vi+1}/{len(variant_keys)} variants ({time.time()-t0:.1f}s)", flush=True)
292:     # Deduplicate declaration rows on the PK (full_name, relpath, sha): the
293:     # same file can legitimately re-open a scope the regex parser collapses,
294:     # and generated files repeat templated names. Keep the first occurrence.
295:     deduped: dict[tuple, tuple] = {}
296:     dup_samples: list[tuple] = []
297:     for row in decl_rows:
298:         key = (row[0], row[5], row[6])
299:         if key in deduped:
300:             if len(dup_samples) < 5:
301:                 dup_samples.append(row)
302:             continue
303:         deduped[key] = row
304:     n_decl_dups = len(decl_rows) - len(deduped)
305:     decl_rows = sorted(deduped.values())
306:     print(f"parsed: decl rows={len(decl_rows)} (dropped {n_decl_dups} PK duplicates; e.g. {dup_samples[:2]}) import rows={len(imports_rows)} ({time.time()-t0:.1f}s)", flush=True)
307: 
308:     # modules table data
309:     modules: dict[str, dict] = {}
310:     for (relpath, sha), v in variants.items():
311:         mod = v["module"]
312:         mm = modules.setdefault(
313:             mod,
314:             {
315:                 "relpath": relpath,
316:                 "layer": layer_of_module(mod),
317:                 "n_variants": 0,
318:                 "project_mask": 0,
319:                 "canonical_sha": sha,
320:                 "canonical_instances": -1,
321:             },
322:         )
323:         mm["n_variants"] += 1
324:         mm["project_mask"] |= v["project_mask"]
325:         if v["n_instances"] > mm["canonical_instances"] or (
326:             v["n_instances"] == mm["canonical_instances"] and sha < mm["canonical_sha"]
327:         ):
328:             mm["canonical_instances"] = v["n_instances"]
329:             mm["canonical_sha"] = sha
330:             mm["relpath"] = relpath
331: 
332:     # global module graph (union over variants): src_module -> internal dsts
333:     graph: dict[str, set[str]] = {m: set() for m in modules}
334:     indeg_variant: dict[str, int] = {m: 0 for m in modules}
335:     for _rel, _sha, src_mod, dst_mod, _layer in imports_rows:
336:         if dst_mod in graph:
337:             graph[src_mod].add(dst_mod)
338:             indeg_variant[dst_mod] += 1
339:     indeg_distinct: dict[str, int] = {m: 0 for m in modules}
340:     for src_mod, dsts in graph.items():
341:         for d in dsts:
342:             indeg_distinct[d] += 1
343: 
344:     # Topological layers on the CANONICAL-variant graph (one content per
345:     # module). The union graph above can contain spurious cycles formed by
346:     # mixing variants of the same module name across projects (notably
347:     # Statements/*, whose module names collide across projects); the canonical
348:     # graph is the one expected to be acyclic, as each of its edges exists in
349:     # a single real project.
350:     canonical_variant = {
351:         m: (mm["relpath"], mm["canonical_sha"]) for m, mm in modules.items()
352:     }
353:     graph_can: dict[str, set[str]] = {m: set() for m in modules}
354:     for rel, sha, src_mod, dst_mod, _layer in imports_rows:
355:         if dst_mod in graph_can and canonical_variant.get(src_mod) == (rel, sha):
356:             graph_can[src_mod].add(dst_mod)
357:     # topological layers: 0 = no internal deps, else 1+max(dep layers)
358:     dependents: dict[str, set[str]] = {m: set() for m in modules}
359:     remaining = {m: len(graph_can[m]) for m in modules}
360:     for src_mod, dsts in graph_can.items():
361:         for d in dsts:
362:             dependents[d].add(src_mod)
363:     from collections import deque
364: 
365:     topo_layer: dict[str, int] = {}
366:     queue = deque(sorted(m for m in modules if remaining[m] == 0))
367:     for m in queue:
368:         topo_layer[m] = 0
369:     while queue:
370:         node = queue.popleft()
371:         for dep_of in sorted(dependents[node]):
372:             cand = topo_layer[node] + 1
373:             if cand > topo_layer.get(dep_of, -1):
374:                 topo_layer[dep_of] = cand
375:             remaining[dep_of] -= 1
376:             if remaining[dep_of] == 0:
377:                 queue.append(dep_of)
378:     cycle_nodes = sorted(set(modules) - set(topo_layer))
379:     for m in cycle_nodes:
380:         topo_layer[m] = -1
381:     print(f"topo layers done; cycle/unplaced nodes: {len(cycle_nodes)}", flush=True)
382: 
383:     # per-Proved-file transitive dependency counts over the global graph
384:     proved_files = []
385:     for proj in projects:
386:         sdir = ARITH / proj / "src" / "Statements"
387:         if sdir.is_dir():
388:             for p in sorted(sdir.glob("*Proved*.lean")):
389:                 relpath = f"Statements/{p.name}"
390:                 proved_files.append((proj, relpath, relpath[:-5].replace("/", ".")))
391: 
392:     def closure(start: str):
393:         seen: set[str] = set()
394:         stack = [start]
395:         while stack:
396:             n = stack.pop()
397:             for d in graph.get(n, ()):  # internal deps only (graph keys)
398:                 if d not in seen:
399:                     seen.add(d)
400:                     stack.append(d)
401:         return seen
402: 
403:     stmt_rows = []
404:     for proj, relpath, module in proved_files:
405:         cl = closure(module)
406:         by_layer = {k: sum(1 for m in cl if layer_of_module(m) == k) for k in ("P", "Q", "R", "Statements")}
407:         stmt_rows.append(
408:             {
409:                 "project": proj,
410:                 "file": relpath,
411:                 "module": module,
412:                 "direct_internal": len(graph.get(module, ())),
413:                 "transitive_total": len(cl),
414:                 "P": by_layer["P"],
415:                 "Q": by_layer["Q"],
416:                 "R": by_layer["R"],
417:                 "Statements": by_layer["Statements"],
418:                 "max_topo_layer": max((topo_layer.get(m, -1) for m in cl), default=-1),
419:             }
420:         )
421: 
422:     # ---- write sqlite ----
423:     if DB_PATH.exists():
424:         DB_PATH.unlink()
425:     con = sqlite3.connect(DB_PATH)
426:     cur = con.cursor()
427:     cur.executescript(
428:         """
429:         CREATE TABLE meta(key TEXT PRIMARY KEY, value TEXT);
430:         CREATE TABLE projects(name TEXT PRIMARY KEY, idx INTEGER);
431:         CREATE TABLE contents(sha256 TEXT PRIMARY KEY, size INTEGER, canonical_relpath TEXT,
432:             canonical_project TEXT, n_instances INTEGER, n_relpaths INTEGER, project_mask INTEGER);
433:         CREATE TABLE files(project TEXT, relpath TEXT, module TEXT, sha256 TEXT, size INTEGER,
434:             PRIMARY KEY(project, relpath));
435:         CREATE TABLE variants(relpath TEXT, sha256 TEXT, module TEXT, size INTEGER,
436:             n_instances INTEGER, project_mask INTEGER, PRIMARY KEY(relpath, sha256));
437:         CREATE TABLE modules(module TEXT PRIMARY KEY, relpath TEXT, layer TEXT, n_variants INTEGER,
438:             project_mask INTEGER, canonical_sha TEXT, topo_layer INTEGER);
439:         CREATE TABLE imports(src_relpath TEXT, src_sha256 TEXT, src_module TEXT, dst_module TEXT, dst_layer TEXT);
440:         CREATE TABLE declarations(full_name TEXT, decl_name TEXT, base_name TEXT, kind TEXT,
441:             enclosing_namespace TEXT, defined_in_relpath TEXT, defined_in_sha256 TEXT,
442:             defined_in_module TEXT, line_no INTEGER, signature TEXT,
443:             PRIMARY KEY(full_name, defined_in_relpath, defined_in_sha256));
444:         CREATE TABLE namespaces_summary(ns_path TEXT PRIMARY KEY, parent TEXT, depth INTEGER,
445:             variant_count INTEGER, instance_count INTEGER, project_mask INTEGER, example_relpath TEXT);
446:         CREATE TABLE symbol_refs(obf_id TEXT PRIMARY KEY, declared INTEGER, refs_variants INTEGER,
447:             refs_instances INTEGER, variant_count INTEGER, project_mask INTEGER, example_relpath TEXT);
448:         CREATE TABLE anchors(readable TEXT, readable_suffix TEXT, obfuscated TEXT, project TEXT,
449:             file TEXT, line_no INTEGER);
450:         """
451:     )
452:     cur.executemany("INSERT INTO projects VALUES (?,?)", [(p, proj_idx[p]) for p in projects])
453:     cur.executemany(
454:         "INSERT INTO contents VALUES (?,?,?,?,?,?,?)",
455:         [
456:             (sha, c["size"], c["canonical_relpath"], c["canonical_project"], c["n_instances"],
457:              len(c["relpaths"]), c["project_mask"])
458:             for sha, c in sorted(contents.items())
459:         ],
460:     )
461:     cur.executemany("INSERT INTO files VALUES (?,?,?,?,?)", files_rows)
462:     cur.executemany(
463:         "INSERT INTO variants VALUES (?,?,?,?,?,?)",
464:         [
465:             (rel, sha, v["module"], v["size"], v["n_instances"], v["project_mask"])
466:             for (rel, sha), v in sorted(variants.items())
467:         ],
468:     )
469:     cur.executemany(
470:         "INSERT INTO modules VALUES (?,?,?,?,?,?,?)",
471:         [
472:             (m, mm["relpath"], mm["layer"], mm["n_variants"], mm["project_mask"],
473:              mm["canonical_sha"], topo_layer.get(m, -1))
474:             for m, mm in sorted(modules.items())
475:         ],
476:     )
477:     cur.executemany("INSERT INTO imports VALUES (?,?,?,?,?)", imports_rows)
478:     cur.executemany("INSERT INTO declarations VALUES (?,?,?,?,?,?,?,?,?,?)", decl_rows)
479:     cur.executemany(
480:         "INSERT INTO namespaces_summary VALUES (?,?,?,?,?,?,?)",
481:         [
482:             (ns, s["parent"], s["depth"], s["variant_count"], s["instance_count"],
483:              s["project_mask"], s["example_relpath"])
484:             for ns, s in sorted(ns_summary.items())
485:         ],
486:     )
487:     declared_bases = {d[2] for d in decl_rows if OBF_RE.fullmatch(d[2] or "")}
488:     cur.executemany(
489:         "INSERT INTO symbol_refs VALUES (?,?,?,?,?,?,?)",
490:         [
491:             (sym, 1 if sym in declared_bases else 0, r["refs_variants"], r["refs_instances"],
492:              r["variant_count"], r["project_mask"], r["example_relpath"])
493:             for sym, r in sorted(symbol_refs.items())
494:         ],
495:     )
496:     meta = {
497:         "built_at_utc": datetime.now(timezone.utc).isoformat(),
498:         "builder": "tools/build_index.py",
499:         "note": "declarations/signatures from line-oriented regex parser; see docs/method-and-scope.md",
500:         "file_instances": str(len(instances)),
501:         "unique_contents": str(len(contents)),
502:         "variants_relpath_sha": str(len(variants)),
503:         "unplaced_topo_nodes": str(len(cycle_nodes)),
504:         "duplicate_declaration_rows_dropped": str(n_decl_dups),
505:     }
506:     cur.executemany("INSERT INTO meta VALUES (?,?)", sorted(meta.items()))
507:     for tbl, col in [
508:         ("imports", "src_module"), ("imports", "dst_module"),
509:         ("declarations", "base_name"), ("declarations", "enclosing_namespace"),
510:         ("declarations", "defined_in_module"), ("declarations", "kind"),
511:         ("files", "sha256"), ("files", "module"), ("modules", "layer"), ("modules", "topo_layer"),
512:     ]:
513:         cur.execute(f"CREATE INDEX idx_{tbl}_{col} ON {tbl}({col})")
514:     con.commit()
515:     con.close()
516:     print(f"sqlite written ({time.time()-t0:.1f}s)", flush=True)
517: 
518:     # ---- reports ----
519:     top_global = sorted(modules, key=lambda m: (-indeg_distinct[m], -indeg_variant[m], m))[:100]
520: 
521:     def md_table(headers, rows):
522:         out = ["| " + " | ".join(headers) + " |", "|" + "|".join("---" for _ in headers) + "|"]
523:         out += ["| " + " | ".join(str(x) for x in r) + " |" for r in rows]
524:         return "\n".join(out)
525: 
526:     kind_counts: dict[str, int] = {}
527:     for d in decl_rows:
528:         kind_counts[d[3]] = kind_counts.get(d[3], 0) + 1
529:     layer_mod_counts: dict[str, int] = {}
530:     for mm in modules.values():
531:         layer_mod_counts[mm["layer"]] = layer_mod_counts.get(mm["layer"], 0) + 1
532:     layer_file_counts: dict[str, int] = {}
533:     for _proj, _rel, mod, _sha, _sz in files_rows:
534:         k = layer_of_module(mod)
535:         layer_file_counts[k] = layer_file_counts.get(k, 0) + 1
536: 
537:     summary = f"""# Index summary
538: 
539: Built by `tools/build_index.py` from `Arithmetic/` (read-only). Database: `index/repo.sqlite`.
540: Parser: line-oriented regex (imports, namespace/section scope stack, declaration headers
541: truncated at first `:=`); see `docs/method-and-scope.md` for limits. This file regenerates.
542: 
543: ## Corpus
544: 
545: - Projects: {len(projects)} ({", ".join(projects)})
546: - File instances: {len(instances)}
547: - Unique contents (sha256): {len(contents)}
548: - Distinct (relpath, sha256) variants: {len(variants)}
549: - Distinct relpaths: {len({r for r, _ in variants})}
550: - Distinct modules: {len(modules)}
551: - Declaration rows across variants: {len(decl_rows)}
552: - Import rows across variants: {len(imports_rows)}
553: - Distinct obfuscated ids referenced: {len(symbol_refs)} ({sum(1 for s in declared_bases if s in symbol_refs)} also declared as a base name somewhere)
554: - Unplaced topo nodes (cycles or unresolved): {len(cycle_nodes)}
555: 
556: ## Files / modules by layer
557: 
558: {md_table(["layer", "file instances", "distinct modules"], [(k, layer_file_counts.get(k,0), layer_mod_counts.get(k,0)) for k in sorted(set(layer_file_counts)|set(layer_mod_counts))])}
559: 
560: ## Declaration kinds (across distinct variants)
561: 
562: {md_table(["kind", "rows"], [(k, kind_counts[k]) for k in sorted(kind_counts, key=lambda k:-kind_counts[k])])}
563: 
564: ## Dominant declaration roots (by enclosing-namespace root, across variants)
565: 
566: {md_table(["root", "declaration rows", "modules defining under root"], [(r, decl_count_by_root[r], len(modules_defining_root.get(r,set()))) for r in sorted(decl_count_by_root, key=lambda r:-decl_count_by_root[r])[:25]])}
567: 
568: ## Topological layers (module graph, internal edges only)
569: 
570: Layer 0 = no internal imports. Values are 1+max(dep layers), computed on the canonical-variant
571: module graph (one content per module; see `docs/method-and-scope.md`). Range here:
572: {min(topo_layer.values()) if topo_layer else '-'}..{max(topo_layer.values()) if topo_layer else '-'}.
573: 
574: {md_table(["topo_layer", "modules"], [(l, sum(1 for v in topo_layer.values() if v==l)) for l in sorted(set(topo_layer.values()))])}
575: 
576: ## Notes
577: 
578: - Cross-project deduplication is by content hash, so a module present unchanged in 15 projects
579:   is parsed once and weighted by instance counts in `symbol_refs` / `namespaces_summary`.
580: - The global module graph unions edges over variants of a module; per-variant edges are kept
581:   in the `imports` table (`src_relpath`, `src_sha256`).
582: - Statement dependency counts use that unioned graph; see `statement_dependencies.md`.
583: """
584:     (INDEX / "summary.md").write_text(summary)
585: 
586:     top_lines = ["# Top modules by in-degree", "",
587:                  "In-degree = number of distinct source modules importing the module in the unioned",
588:                  "module graph (`P`/`Q`/`R`/`Statements`); variant count counts distinct file variants.", "",
589:                  "## Global top 100", "",
590:                  md_table(["rank", "module", "layer", "topo_layer", "indegree_distinct_src", "imports_from_variants", "variants", "projects"],
591:                           [(i+1, m, modules[m]["layer"], topo_layer.get(m,-1), indeg_distinct[m], indeg_variant[m], modules[m]["n_variants"], popcount(modules[m]["project_mask"])) for i, m in enumerate(top_global)])]
592:     for root in ("w357961", "w387988", "w439130"):
593:         cand = modules_defining_root.get(root, set())
594:         ranked = sorted(cand, key=lambda m: (-indeg_distinct[m], -indeg_variant[m], m))[:100]
595:         top_lines += ["", f"## Top 100 modules defining declarations under `{root}` ({len(cand)} modules)", "",
596:                       md_table(["rank", "module", "indegree_distinct_src", "imports_from_variants"],
597:                                [(i+1, m, indeg_distinct[m], indeg_variant[m]) for i, m in enumerate(ranked)])]
598:     (INDEX / "top_modules.md").write_text("\n".join(top_lines) + "\n")
599: 
600:     # namespace hierarchy depth<=3
601:     children: dict[str, list[str]] = {}
602:     for ns, s in ns_summary.items():
603:         children.setdefault(s["parent"], []).append(ns)
604:     hier = ["# Namespace hierarchy (depth ≤ 3)", "",
605:             "Counts are distinct variants in which the namespace appears (explicit `namespace` or as a",
606:             "prefix of a declaration's enclosing namespace); projects = project-mask popcount.", ""]
607:     def emit(parent: str, depth: int):
608:         kids = sorted(children.get(parent, []), key=lambda n: (-ns_summary[n]["variant_count"], n))
609:         for ns in kids:
610:             s = ns_summary[ns]
611:             hier.append(f"{'  '*(depth-1)}- `{ns}` — variants {s['variant_count']}, instances {s['instance_count']}, projects {popcount(s['project_mask'])}, e.g. `{s['example_relpath']}`")
612:             if depth < 3:
613:                 emit(ns, depth + 1)
614:     emit("", 1)
615:     (INDEX / "namespace_hierarchy.md").write_text("\n".join(hier) + "\n")
616: 
617:     stmt_md = ["# Per-statement transitive dependency counts", "",
618:                "One row per `*Proved*.lean` file (56 files). Counts are distinct internal modules in the",
619:                "transitive closure over the unioned module graph starting at the Proved file's module.", "",
620:                md_table(["project", "proved_file", "direct_internal", "transitive_total", "P", "Q", "R", "Statements", "max_topo_layer"],
621:                         [(r["project"], f"`{r['file']}`", r["direct_internal"], r["transitive_total"], r["P"], r["Q"], r["R"], r["Statements"], r["max_topo_layer"]) for r in sorted(stmt_rows, key=lambda r:(r["project"], r["file"]))])]
622:     (INDEX / "statement_dependencies.md").write_text("\n".join(stmt_md) + "\n")
623:     tsv = ["project\tfile\tmodule\tdirect_internal\ttransitive_total\tP\tQ\tR\tStatements\tmax_topo_layer"]
624:     for r in sorted(stmt_rows, key=lambda r: (r["project"], r["file"])):
625:         tsv.append("\t".join(str(r[k]) for k in ("project","file","module","direct_internal","transitive_total","P","Q","R","Statements","max_topo_layer")))
626:     (INDEX / "statement_dependencies.tsv").write_text("\n".join(tsv) + "\n")
627: 
628:     # Q topology for Phase 2
629:     qmods = sorted((m for m in modules if m.startswith("Q.")), key=lambda m: (topo_layer.get(m, 9999), m))
630:     decl_by_module_variant = {}
631:     for d in decl_rows:
632:         key = (d[5], d[6])
633:         decl_by_module_variant[key] = decl_by_module_variant.get(key, 0) + 1
634:     qlines = ["module\trelpath\ttopo_layer\tvariants\tprojects\tdirect_Q_imports\tdirect_internal_imports\tdecls_canonical_variant\tcanonical_sha"]
635:     for m in qmods:
636:         mm = modules[m]
637:         rel = mm["relpath"]
638:         decls_can = decl_by_module_variant.get((rel, mm["canonical_sha"]), 0)
639:         direct_all = sorted(graph_can.get(m, ()))
640:         direct_q = sorted(d for d in direct_all if d.startswith("Q."))
641:         qlines.append("\t".join(map(str, [m, rel, topo_layer.get(m, -1), mm["n_variants"], popcount(mm["project_mask"]),
642:                                           ";".join(direct_q), len(direct_all), decls_can, mm["canonical_sha"][:12]])))
643:     (INDEX / "q_modules.tsv").write_text("\n".join(qlines) + "\n")
644: 
645:     print(f"reports written; total {time.time()-t0:.1f}s", flush=True)
646:     return 0
647: 
648: 
649: def os_sep() -> str:
650:     import os
651:     return os.sep
652: 
653: 
654: if __name__ == "__main__":
655:     sys.exit(main())

---

## Assistant

_Thinking:_



**Tool: shell**

**Input:**
```json
{
  "command": "wc -l tools/q_names.py tools/extract_anchors.py; python3 -c \"\nimport json, collections\nfor f in ['maps/symbols.json','maps/namespaces.json','maps/modules.json']:\n d=json.load(open(f)); print(f, len(d))\n print(list(d.items())[:2])\n\"\nls -lh index/repo.sqlite; sqlite3 index/repo.sqlite \".tables\" 2>/dev/null || python3 -c \"import sqlite3; c=sqlite3.connect('index/repo.sqlite'); print([r for r in c.execute(\\\"select name from sqlite_master where type='table'\\\")])\"\n"
}
```

     758 tools/q_names.py
     306 tools/extract_anchors.py
    1064 total
maps/symbols.json 862
[('v015092', {'confidence': 'medium', 'defined_in': 'Q/M87013.lean', 'defined_in_modules': ['Q.M87013'], 'defined_in_relpaths': ['Q/M87013.lean'], 'kind': 'def', 'kinds': ['def'], 'name': 'consBit', 'namespace': 'w552359.w105355', 'namespaces': ['w552359.w105355'], 'notes': 'Q curated name from definition/statement (tools/q_names.py). Contexts: w552359.w105355.v015092 (def, Q.M87013, Q/M87013.lean:12) -> consBit', 'source': 'file'}), ('v027222', {'confidence': 'medium', 'defined_in': 'Q/M63675.lean', 'defined_in_modules': ['Q.M63675'], 'defined_in_relpaths': ['Q/M63675.lean'], 'kind': 'lemma', 'kinds': ['lemma'], 'name': 'exists_sampling_shifts', 'namespace': 'w983227', 'namespaces': ['w983227'], 'notes': 'Q curated name from definition/statement (tools/q_names.py). Contexts: w983227.v027222 (lemma, Q.M63675, Q/M63675.lean:12) -> exists_sampling_shifts', 'source': 'file'})]
maps/namespaces.json 106
[('Comp', {'confidence': 'exact', 'name': 'Comp', 'notes': 'Q namespace; readable path is descriptive/invented unless the source segment was already readable (Comp, W, M).', 'source': 'file'}), ('W', {'confidence': 'exact', 'name': 'W', 'notes': 'Q namespace; readable path is descriptive/invented unless the source segment was already readable (Comp, W, M).', 'source': 'file'})]
maps/modules.json 62
[('Q.M01956', {'confidence': 'high', 'path': 'Q.Perm.SortingSpec', 'projects': 15, 'relpath': 'Q/M01956.lean', 'source': 'file', 'summary': 'comparator step, sorts predicate, sorting-existence statement', 'topo_layer': 4, 'variants': 1}), ('Q.M04127', {'confidence': 'high', 'path': 'Q.W.Bit', 'projects': 15, 'relpath': 'Q/M04127.lean', 'source': 'file', 'summary': 'W.F = ZMod 2', 'topo_layer': 0, 'variants': 1})]
-rw-r--r--@ 1 ggjon  staff   289M 15 Dec 21:45 index/repo.sqlite
anchors             files               modules             symbol_refs       
contents            imports             namespaces_summary  variants          
declarations        meta                projects          


---

## Assistant

**Tool: read**

**Input:**
```json
{
  "path": "tools/q_names.py"
}
```

Read file tools/q_names.py, lines 1-575
1: """Hand-curated readable names for Q/ (Phase 2).
2: 
3: Maps are keyed by obfuscated declaration (full name or leaf).  Names are
4: proposals inferred from the definition/statement in the file (source="file");
5: they are NOT recovered originals except where the leaf was already readable.
6: Confidence: high = definition/statement essentially determines the concept,
7: medium = descriptive name from the statement, low = opaque context.
8: 
9: LEAF_NAMES: leaf -> (name, confidence, note) used when the same leaf name is
10: appropriate in every Q namespace where it occurs.
11: FULL_NAMES: full obfuscated name -> (name, confidence) context-specific
12: overrides for reused/contested leaves.
13: """
14: from __future__ import annotations
15: 
16: # leaf -> (proposed leaf name, confidence, note)
17: LEAF_NAMES: dict[str, tuple[str, str, str]] = {
18:     # --- pattern leaves reused across predicate families (closure lemmas) ---
19:     "v078602": ("sum", "medium", "finite-sum closure lemma in every context (Cone, seminorms, weighted-degree predicates, Witt memI/memR, sum type)"),
20:     "v227210": ("prod", "medium", "finite-product closure lemma in every context"),
21:     "v665726": ("zero", "medium", "zero membership/closure lemma"),
22:     "v480196": ("neg", "medium", "negation closure lemma"),
23:     "v122109": ("one", "medium", "unit/one case: arity-1 dependence and WittVector 1 membership"),
24:     "v910903": ("proj", "high", "coordinate projection lemma in both contexts"),
25:     "w881442": ("triangle", "high", "triangle inequality (field of w879582; lemma for d of a multiplicative phi)"),
26:     "w236842": ("bound", "medium", "bound lemma/field: Cone bound field, seminorm bound by card, Base bound"),
27:     "w345583": ("quadCond", "medium", "four-point/quadrilateral condition: field of w879582 and the corresponding theorem for d of a multiplicative phi"),
28:     # --- Q.M15940 / kernel basics ---
29:     "v949032": ("subord", "medium", "S is obtained from T by a local kernel A (notation for bundled version is \u227c); existential definition in Q/M15940"),
30:     "w557501": ("sumOf", "medium", "F is a sum of r elements satisfying P"),
31:     "v188849": ("Cube", "medium", "abbrev Fin n -> ZMod 2, the hypercube vertex type; type is exact, name is invented"),
32:     "w049739": ("walsh", "medium", "matrix (-1)^(x.y) over a field, the Walsh/Hadamard character matrix"),
33:     # --- Q.M17382 Comp ---
34:     "v777704": ("ind", "high", "indicator: if p then 1 else 0 (in Comp over ZMod 2 and in kernel namespace over a field)"),
35:     "w077934": ("ind_apply", "medium", "indicator applied: Comp context ind(a=1)=a over ZMod 2; kernel context ind p = if p then 1 else 0"),
36:     "w843220": ("dependsOne", "medium", "exists a single coordinate i and a computable unary phi with f x = phi (x i)"),
37:     "w733006": ("encode", "high", "finFunctionFinEquiv encoding Fin n -> ZMod 2 as a number < 2^n"),
38:     "w513146": ("encode_lt", "high", "encode a < 2^n"),
39:     "w410035": ("encode_eq_sum", "high", "encode a = sum of bits weighted by 2^i"),
40:     "w323031": ("encode_injective", "high", "encode is injective"),
41:     "w687516": ("decode", "high", "inverse of encode via Function.invFun"),
42:     "w042790": ("encode_decode", "high", "encode (decode k) = k for k < 2^n"),
43:     "w674535": ("modCount_le", "medium", "interval-closed finset: #{p in S | p % q = j} * q <= #S + q"),
44:     # --- Q.M19235 Cone ---
45:     "v600148": ("compactSlice", "medium", "{f in C | f 1 = 1} is compact for a Cone"),
46:     "v036057": ("subcone", "medium", "subcone cut out by finitely many ratio inequalities R"),
47:     "v054060": ("exists_exact", "medium", "epsilon-approximate cone inequalities are exactified by an ultrafilter limit"),
48:     "w768470": ("le_or_ge", "medium", "dichotomy: some g in the slice has l * g U <= g (S*U) for all U, or the reverse"),
49:     "v490912": ("exists_multiplicative", "medium", "some g in the slice is multiplicative: g (S*U) = g S * g U"),
50:     # --- Q.M38425 seminorms ---
51:     "w595371": ("pairProd", "medium", "pairing of kernels: (S prod T) z = S (fst z) * T (snd z)"),
52:     "w795022": ("atProd", "medium", "G evaluated at the o-coordinate paired with the second components"),
53:     "w216074": ("sum_at", "medium", "finite sum at coordinate o is subordinate to atProd"),
54:     "w585529": ("sum_at_of", "medium", "corollary form of sum_at"),
55:     "w841908": ("ind_true", "high", "ind True = 1"),
56:     "w864118": ("ind_false", "high", "ind False = 0"),
57:     "w123454": ("ind_and", "high", "ind p * ind q = ind (p and q)"),
58:     "w781523": ("ind_prod", "high", "product of indicators = ind of forall"),
59:     "w963056": ("sum_ind_eq", "high", "sum_i ind(a=i) f i = f a"),
60:     "w967944": ("sum_ind_eq'", "high", "sum_i ind(i=a) f i = f a"),
61:     "w662671": ("Bundle", "medium", "bundled kernel: a type X with Fintype and f : (V -> X) -> K"),
62:     "w482155": ("mkBundle", "medium", "bundle a kernel function with its type"),
63:     "v100803": ("Subadditive", "medium", "psi monotone for subordination, subadditive, zero on 0"),
64:     "v163401": ("mono_apply", "medium", "Subadditive.mono applied to unbundled kernels"),
65:     "v812981": ("le_card_mul", "medium", "psi of a sum bounded by card times uniform bound"),
66:     "v479103": ("nonneg", "high", "0 <= psi T for a Subadditive psi"),
67:     "w993582": ("delta_subord", "medium", "point-mass kernel at y is subordinate to any T nonzero somewhere"),
68:     "w222460": ("cone_subadditive", "medium", "the set of Subadditive psi is a Cone"),
69:     "w467740": ("Multiplicative", "medium", "Subadditive phi with phi 1 = 1 and phi (S*T) = phi S * phi T"),
70:     "v207317": ("one_le_of_ne_zero", "medium", "1 <= phi T when T is nonzero somewhere"),
71:     "w033326": ("coord_le_one", "medium", "phi of a one-coordinate factor is <= 1"),
72:     "w857491": ("prodPow", "medium", "product over i of T applied to the i-th slice"),
73:     "v419109": ("refl", "high", "subordination is reflexive (lemma leaf in FULL_NAMES context also)"),
74:     "v807956": ("factor_at", "medium", "subordination from a one-coordinate factor a at o"),
75:     # --- Q.M32042 Witt defs ---
76:     "w821299": ("wtDegLE", "high", "all support weights <= N"),
77:     "w423888": ("wtDegGE", "high", "all support weights >= s"),
78:     "w560912": ("Filtration", "high", "graded filtration F : Z -> AddSubgroup S with one and mul"),
79:     "w765952": ("powWt", "medium", "weight (i,j) |-> p^j"),
80:     "w587820": ("powWtComp", "medium", "weight supported on component i: if v.1 = i then p^v.2 else 0"),
81:     "w961203": ("poleWt", "medium", "weight: if v.1 = i0 and v.2 != 0 then p^v.2 else 0"),
82:     "w579066": ("singleWt", "medium", "indicator weight of (i,0)"),
83:     "w544706": ("succPowWt", "medium", "weight (j+1) * p^j"),
84:     "w246166": ("mulPowWt", "medium", "weight: 1 at j=0 else j * p^j"),
85:     "w184331": ("rankFn", "medium", "coding (i,j) |-> j*n + i used as the rank rk"),
86:     "w265716": ("memI", "medium", "Witt membership I: coeff j in F (gamma * p^j); cross-referenced by toR/toI lemma names"),
87:     "w790130": ("memR", "medium", "Witt membership R: coeff j in F ((gamma+j) * p^j); cross-referenced by toR/toI lemma names"),
88:     "v089970": ("matAct", "medium", "matrix mulVec over Witt vectors via base-change map"),
89:     "w261492": ("wittOneSeq", "medium", "Witt vector with coeff 0 = 1 and coeff j = y j for j >= 1"),
90:     "w667821": ("wittMonomial", "medium", "teich(y(i,0)) * (seq from i0)^(e i) * (1 or seq from i)"),
91:     "w279396": ("rankLower", "medium", "tau (X v) - X v supported on ranks < rk v"),
92:     "w633124": ("SubstSystem", "medium", "abstract substitution system T with weight/rank/ker axioms"),
93:     "w469112": ("commT", "medium", "tau commutes with taking coefficients of T i"),
94:     "v174850": ("ExpFn", "medium", "abbrev Fin n x Fin (m+1) -> Nat, bounded exponents"),
95:     "v296260": ("wtSeries", "medium", "sum over exponents a with A a of x^(a.wt w) in ENNReal"),
96:     "v052606": ("GoodPoly", "medium", "predicate structure (ne/supp/deg/up/lo/pole) for the good polynomial in the elimination"),
97:     # --- Q.M18194 weight lemmas ---
98:     "w043993": ("weight_single", "high", "weight of Finsupp.single v 1"),
99:     "w431434": ("support_C", "high", "support of C c is {0}"),
100:     "w817471": ("support_X", "high", "support of X v is {single v 1}"),
101:     "w738450": ("wtDegLE_iff", "high", "wtDegLE iff weightedTotalDegree <= N"),
102:     "w139975": ("wtd_mul", "high", "weightedTotalDegree of a product over a domain"),
103:     "v873494": ("of_dvd", "medium", "wtDegLE passes to divisors"),
104:     "v058612": ("of_mul", "medium", "wtDegGE of a product with nonzero constant coeff passes to the factor"),
105:     "w023605": ("supported_of_dvd", "medium", "supported passes to divisors over a domain"),
106:     "v246913": ("homogenize", "high", "aeval sending X v to C (X v) * X^(w v); coefficients are weighted homogeneous components"),
107:     "w495939": ("homogenize_monomial", "high", "homogenize of a monomial"),
108:     "w273238": ("coeff_homogenize", "high", "coeff of homogenize is weightedHomogeneousComponent"),
109:     "w869569": ("homogenize_eq_zero", "high", "homogenize P = 0 -> P = 0"),
110:     "w721540": ("natDegree_homogenize", "high", "natDegree of homogenize = weightedTotalDegree"),
111:     "w290946": ("wtDegGE_iff_dvd", "high", "wtDegGE iff X^s divides homogenize"),
112:     "w889348": ("supported_iff", "high", "supported t iff wtDegLE for the 0/1 weight of t"),
113:     "w178168": ("mvFiltration", "high", "Filtration on MvPolynomial by Finsupp.weight u <= x"),
114:     "w731466": ("mem_iff", "high", "membership in mvFiltration unfolds to the weight bound"),
115:     "w957124": ("monotone", "high", "mvFiltration is monotone in the grade"),
116:     "w789809": ("C_mem", "high", "C c lies in grade 0"),
117:     "w901833": ("X_mem", "high", "X v lies in grade u v"),
118:     "w891024": ("weight_intCast", "medium", "integer weight of a nat weight equals the cast"),
119:     "w335715": ("mem_iff_wtDegLE", "high", "mvFiltration membership iff wtDegLE"),
120:     "w978790": ("mem_iff_wtDegGE", "high", "negative mvFiltration membership iff wtDegGE"),
121:     "v456241": ("intCast_mem", "medium", "integer casts lie in grade 0 of any Filtration"),
122:     "v912193": ("aeval_mem_of_eq", "medium", "aeval lands in grade x when all support weights equal x"),
123:     "w380315": ("aeval_mem", "medium", "aeval lands in grade x when support weights are <= x (monotone filtration)"),
124:     # --- Q.M19258 theta/derivation coeff ---
125:     "v384309": ("isolate", "high", "aeval sending X v to Polynomial.X and other variables to constants"),
126:     "w817998": ("isolate_X", "high", "isolate v (X v) = Polynomial.X"),
127:     "w871458": ("eval_isolate", "high", "evaluating isolate v f at X v recovers f"),
128:     "w839697": ("isolate_of_supported", "medium", "isolate fixes supported polynomials avoiding v (as constants)"),
129:     "w584355": ("coeffsIn", "medium", "all coefficients of P lie in the subalgebra S"),
130:     "v235622": ("coeffsIn_pow", "medium", "coeffsIn S (X^m)"),
131:     "v367928": ("coeffsIn_derivative", "medium", "coeffsIn closed under derivative"),
132:     "w897613": ("coeffsIn_isolate", "medium", "isolate of a supported polynomial has coefficients in supported (s \\ {v})"),
133:     "w916171": ("isolate_eval", "medium", "isolate v (P.eval (X v)) = P when coeffs avoid v"),
134:     "w745193": ("eq_zero_of_eval", "medium", "P.eval (X v) = 0 and coeffsIn -> P = 0"),
135:     "w685942": ("derivCoeff", "medium", "coefficientwise derivation of a polynomial"),
136:     "w097510": ("coeff_derivCoeff", "high", "coeff of derivCoeff is the derivation of the coeff"),
137:     "w998489": ("deriv_eval", "high", "chain rule: delta (P.eval x) formula"),
138:     # --- Q.M56470 derivation main ---
139:     "w088531": ("derivation_supported", "medium", "a derivation preserving supported generators preserves supported polynomials"),
140:     "v267199": ("indepOf", "medium", "all pderiv (i,l) f = 0: f is independent of the i-th Witt components"),
141:     "w583910": ("supported_mono", "high", "supported is monotone in j for the prefix sets"),
142:     "w020671": ("X_mem_prefix", "medium", "X (i,l) is in supported (prefixSet i j) for l < j"),
143:     "w000940": ("pderiv_eq_zero_of_ge", "medium", "pderiv (i,l) f = 0 for l >= j on supported (prefixSet i j)"),
144:     "w432523": ("pderiv_supported", "medium", "pderiv preserves supported (prefixSet i j)"),
145:     "w698356": ("D_X_eq", "medium", "recurrence solved for D (X (i,j))"),
146:     "w320738": ("D_X_supported", "medium", "D (X (i,j)) lies in supported (prefixSet i j)"),
147:     "w735934": ("D_X_succ", "medium", "one-step decomposition of D (X (i,j+1))"),
148:     "w588131": ("D_supported", "medium", "D preserves supported (prefixSet i j) under the recursion hypotheses"),
149:     "w422524": ("eq_zero_of_mul_natCast", "medium", "x * (m : poly) = 0 with p not dividing m gives x = 0 in char p"),
150:     "w920414": ("kernel_eq", "medium", "D f = b * D (X (i,j)) with b independent forces b = 0 and f independent"),
151:     "w521432": ("pderiv_eq_zero", "medium", "D F = 0 forces all pderiv (i,j) F = 0"),
152:     "w386705": ("not_irreducible", "medium", "all partial derivatives zero implies F not irreducible over a perfect ring"),
153:     # --- Q.M29380 log distance ---
154:     "w216611": ("le_of_poly_bound", "medium", "x^n <= C (n+1)^e y^n for all n implies x <= y"),
155:     "w106685": ("card_mono", "medium", "phi of the triple-equality indicator is monotone in card X"),
156:     "w989186": ("pow_fin", "medium", "phi for Fin n -> X is the n-th power"),
157:     "w214152": ("one_le", "medium", "1 <= phi of the triple-equality indicator (X nonempty)"),
158:     "v881741": ("nonneg_g_triple", "medium", "0 <= g phi u v w"),
159:     "w147118": ("nonneg_d", "medium", "0 <= d phi u v"),
160:     "w807288": ("bool_eq", "medium", "phi for Bool equals 2^(g phi u v w)"),
161:     "w546453": ("card_pow_g", "medium", "phi for X equals (card X)^(g phi u v w)"),
162:     "w101718": ("le_pow", "medium", "phi <= 2^(r * g) when card X <= 2^r"),
163:     "w348379": ("pow_le", "medium", "2^(r * g) <= phi when 2^r <= card X"),
164:     "w900100": ("le_of_pow_two_le", "medium", "2^a <= 2^b implies a <= b"),
165:     "w471543": ("self", "high", "d phi u u = 0"),
166:     "w217815": ("le_one", "medium", "d phi u v <= 1"),
167:     "v301926": ("sum_le", "medium", "phi of a two-coordinate sum bounded by 2^(r * d phi p q)"),
168:     "v866139": ("d_comm", "medium", "d phi u v = d phi v u"),
169:     # --- Q.M65999 metric axioms ---
170:     "v445937": ("between", "high", "c lies at fraction r from x to y in distance d"),
171:     "w879582": ("MetricLike", "medium", "structure of closure properties (self/comm/triangle/pull/scale/lim/quadCond/sat) for a class of distances"),
172:     "o153732": ("nonneg", "high", "0 <= d x y for MetricLike distances"),
173:     "w187560": ("cross_le", "low", "2 * d b e <= d b' e + d b e' for points on two geodesics (see statement)"),
174:     "v584265": ("betweenUnique", "medium", "two r-between points are at distance 0"),
175:     "w821715": ("between_self", "high", "x is an r-between point of x and x"),
176:     "w973788": ("ultrafilter_limit", "medium", "pointwise bounded functions have a pointwise ultrafilter limit"),
177:     "w207321": ("isometricLine", "medium", "gamma is an isometric line for d on [-1,2]: d (gamma s) (gamma t) = |s-t|"),
178:     "w931289": ("distProfile", "medium", "L is the distance profile d (gamma s) A along an isometric line in an S-space"),
179:     "w536022": ("isNormFn", "medium", "N with S (fun u v => N (u-v)), homogeneous, N (1,0) = 1"),
180:     "v964276": ("between_of_line", "medium", "convex combinations along an isometric line are between points"),
181:     "w994276": ("lipschitz", "medium", "L s <= L t + |s-t|"),
182:     "w026007": ("convexOn", "high", "L is convex on [-1,2]"),
183:     "v187407": ("slope_limit", "medium", "directional slopes (L (e s) - L 0)/e converge to beta * s"),
184:     "w245231": ("sat_iter", "medium", "iterated saturation: n-step geodesic closure with stages P k"),
185:     "v439092": ("tangentSpace", "medium", "quotient of O(e)-curves at o carries an S-distance (tangent space)"),
186:     "w098123": ("flatten_metric", "medium", "construction of a flat 2-variable S-distance dominating the profile L"),
187:     # --- Q.M96161 coeff extraction ---
188:     "v208596": ("asFinsupp", "high", "Finsupp.equivFunOnFinite.symm of a function on a finite type"),
189:     "w395617": ("apply_asFinsupp", "medium", "asFinsupp J c = J c (simp lemma)"),
190:     "v957874": ("linPoly", "medium", "linear form sum_c monomial (single c 1) (v c)"),
191:     "v071449": ("matCoeff", "medium", "coefficient J of prod_c (linPoly (M c))^(I c): a permanent-like matrix coefficient"),
192:     "w904096": ("rename_linPoly", "high", "rename of a linear form"),
193:     "v831783": ("permute", "medium", "matCoeff is equivariant under permuting C"),
194:     "v639631": ("delta", "medium", "matCoeff of a permutation matrix is the delta on I = J o e"),
195:     "w684421": ("coeff_bool", "medium", "coefficient over Bool x C factors as a product"),
196:     "w279451": ("exponentBox", "medium", "piFinset of exponent functions bounded by m"),
197:     "w299174": ("mem_box", "medium", "wt S <= m implies S in the exponent box"),
198:     "w869194": ("wtPairSet", "medium", "pairs in the box with wt sum <= j"),
199:     "w899411": ("exists_factor", "medium", "coefficient factorization through wtPairSet x Fin (j+1)"),
200:     "w917542": ("natDegree_H_le", "medium", "natDegree (H r (b+1)) <= 2b"),
201:     "w429079": ("pow_dvd_H", "medium", "X^n divides the H-orthogonality expression"),
202:     "v500975": ("levelSet", "medium", "{S in box m | wt S = m and sum S = l}"),
203:     "v031281": ("factorable", "medium", "T factors through a finite wtPairSet index set"),
204:     "v629579": ("partitionOfOne", "medium", "identity matrix decomposed into factorable pieces Psi j (capstone of Q/M96161)"),
205:     # --- Q.M15210 series ---
206:     "w320817": ("tsum_geometric", "high", "multivariate geometric tsum over Fin n -> Nat"),
207:     "w580340": ("le_sum", "medium", "beta * t^beta <= sum_{i<beta} t^i for 0<=t<=1"),
208:     "v965844": ("sum_le", "medium", "sum_{i<alpha} t^i <= alpha"),
209:     "w838954": ("mul_sum_le", "medium", "beta * sum_alpha <= alpha * sum_beta for beta <= alpha"),
210:     "w788308": ("one_sub_le", "medium", "beta * (1 - t^alpha) <= alpha * (1 - t^beta)"),
211:     "w179169": ("pow_one_sub_le", "medium", "beta t^beta (1 - t^alpha) <= alpha (1 - t^beta)"),
212:     "v990047": ("ennreal_inv", "medium", "(1 - x^k)^{-1} in ENNReal is ofReal of the real version"),
213:     "v795506": ("ennreal_pow", "medium", "x^k in ENNReal is ofReal (toReal^k)"),
214:     "w198526": ("toReal_lt_one", "high", "x < 1 in ENNReal implies toReal x < 1"),
215:     "w109562": ("tsum_geometric_fintype", "high", "geometric tsum over a fintype index"),
216:     "w077335": ("wtSeries_true", "medium", "wtSeries with True predicate equals the product formula"),
217:     "w097413": ("inv_le", "medium", "beta * (1-x^beta)^{-1} <= alpha * (1-x^alpha)^{-1} in ENNReal"),
218:     "w604346": ("pow_inv_le", "medium", "beta * x^beta * (1-x^beta)^{-1} <= alpha * (1-x^alpha)^{-1}"),
219:     "w456075": ("wtSeries_le", "medium", "bound (m+2) * wtSeries ... under x^T = 2^{-1} (see statement)"),
220:     # --- Q.M49862 ---
221:     "w211542": ("tsum_tail", "high", "tail geometric tsum from d onward"),
222:     "w701961": ("exists_kernel", "medium", "strict series inequality gives a nonzero kernel vector u for M"),
223:     # --- Q.M56457 bounds ---
224:     "w594090": ("doubleFact_le", "medium", "(prod (2j+2))^2 <= 4(m+1) (prod (2j+1))^2"),
225:     "w872700": ("prod_le", "medium", "prod (2j+2) <= 2 * 2^h * prod (2j+1) when m+1 <= 4^h"),
226:     "w578187": ("prod_le_range", "medium", "range-m version of prod_le"),
227:     "w531782": ("prod_shift", "medium", "prod (2j+4) = (m+1) prod (2j+2)"),
228:     "w011875": ("prod_mono", "medium", "pointwise ratio bounds give a product bound with constant c"),
229:     "w557721": ("lt_one_of_pow_eq", "medium", "z^(2T) = 2^{-1} in ENNReal implies z < 1"),
230:     "v455516": ("inv_mono", "medium", "c * (1-x^(ce))^{-1} <= d * (1-x^(de))^{-1} in ENNReal"),
231:     "w406458": ("wt_add", "medium", "wt is additive in the exponent"),
232:     "w474159": ("wtSeries_le_prod", "medium", "c * x^K * wtSeries <= product of inverse terms"),
233:     "w835592": ("pow_eq_one", "medium", "2^u * z^(2uT) = 1 when z^(2T) = 2^{-1}"),
234:     "w502937": ("wtSeries_true_sq", "medium", "wtSeries at z^2 with True equals the squared product formula"),
235:     "w373365": ("wtSeries_bound_comp", "medium", "2^u * wtSeries_{comp} <= 2 * 2^h * wtSeries_true at z^2"),
236:     "w484346": ("wtSeries_bound_pole", "medium", "2^u 2^(ln) * wtSeries_{pole} <= ... * wtSeries_true"),
237:     # --- Q.M57844 ---
238:     "w599539": ("mono", "high", "wtSeries is monotone in the predicate (lemma leaf in v028199 namespace)"),
239:     "v193183": ("cancel_pow_two", "medium", "cancel 2^k multiplication in ENNReal"),
240:     "w905617": ("wtSeries_ne_zero_top", "medium", "wtSeries at w544706 is neither 0 nor top"),
241:     "w482107": ("tsum_eq_pow", "medium", "sum over exponents of (2^{-1})^(sum e) equals 2^n"),
242:     "v655071": ("exists_wtSeries_bound", "medium", "exists c with the wtSeries smallness conclusion (see statement)"),
243:     # --- Q.M90070 ghost ---
244:     "w698249": ("coeff_one", "medium", "coeff 1 of f is the derivative at 0"),
245:     "w092235": ("sum_eq_ghost", "medium", "Witt ghost component sum formula for a polynomial Witt vector"),
246:     "w020149": ("eval_zero_coeff", "medium", "evaluating a coefficient at 0 recovers the Witt coefficient"),
247:     "w631592": ("sum_eq_zero", "medium", "the ghost-derivative sum vanishes (domain, char zero)"),
248:     "w884104": ("sum_eq_zero'", "medium", "same vanishing without the domain/charzero hypotheses (see statement)"),
249:     # --- Q.M07981 resultant ---
250:     "w252437": ("taylor_coeff", "medium", "top coefficient is unchanged by Taylor shift"),
251:     "w644223": ("resultant_taylor", "high", "resultant is invariant under Taylor shift"),
252:     "w000740": ("sylvester_degGE", "medium", "Sylvester entries inherit wtDegGE bounds"),
253:     "w748020": ("resultant_degGE", "medium", "resultant inherits a wtDegGE bound"),
254:     "w439877": ("resultant_degLE", "medium", "resultant inherits wtDegLE ((m+n) N)"),
255:     "w610613": ("resultant_mem", "medium", "resultant lies in any subring containing the coefficients"),
256:     "w462185": ("resultant_ne_zero", "medium", "resultant of coprime nonzero polynomials is nonzero"),
257:     # --- Q.M11001 isolate ---
258:     "w679729": ("isolateVar", "high", "mvPolynomial equiv isolating variable y as the new Polynomial variable"),
259:     "w456816": ("isolateMap", "high", "ring-hom version of isolateVar into (MvPolynomial sigma k)[X]"),
260:     "w601609": ("isolateMap_eq", "medium", "isolateMap agrees with isolateVar followed by rename"),
261:     "w509853": ("map_X_self", "high", "isolateMap y (X y) = Polynomial.X"),
262:     "w385059": ("map_X_of_ne", "high", "isolateMap y (X u) = C (X u) for u != y"),
263:     "w465130": ("map_C", "high", "isolateMap y (C a) = Polynomial.C (C a)"),
264:     "w488382": ("coeff_coeff_isolate", "medium", "double coefficient formula for isolateMap"),
265:     "w953891": ("support_coeff_isolate", "medium", "support of coefficients of isolateMap"),
266:     "w910399": ("weight_add_single", "high", "weight of b + single y i"),
267:     "w590293": ("wtDegLE_coeff_isolate", "medium", "wtDegLE bound for coefficients of isolateMap P"),
268:     "w393009": ("wtDegGE_coeff_isolate", "medium", "wtDegGE bound for coefficients of isolateMap P"),
269:     "w873809": ("natDegree_mul_le", "medium", "natDegree (isolateMap P) * w y <= N"),
270:     "w283897": ("coeff_supported_lt", "medium", "coefficients of isolateMap are supported below rk y"),
271:     "w751960": ("map_supported", "medium", "isolateMap sends supported s (y not in s) polynomials to constants"),
272:     "w144387": ("natDegree_isolateMap", "medium", "natDegree of isolateMap equals natDegree of isolateVar"),
273:     # --- Q.M28248 poly filtration / systems ---
274:     "w757011": ("polyFiltration", "high", "Filtration on (MvPolynomial sigma k)[X] by weight u c + e * a <= x"),
275:     "w547242": ("mem_polyFiltration_iff", "medium", "membership in polyFiltration unfolds"),
276:     "w295301": ("monotone_polyFiltration", "medium", "polyFiltration is monotone"),
277:     "w661711": ("algebraMap_mem_poly", "medium", "algebraMap lands in grade 0 of polyFiltration"),
278:     "w560129": ("T_mem_poly", "medium", "T preserves polyFiltration grades under variable hypotheses"),
279:     "w108030": ("weight_neg", "medium", "weight for negated nat weights"),
280:     "w393267": ("coeff_supported_T", "medium", "coefficients of T P stay supported on t"),
281:     "w858843": ("coeff_weight_le", "medium", "SubstSystem coefficients satisfy the weight bound"),
282:     "w735425": ("coeff_wtDegGE", "medium", "SubstSystem coefficients inherit wtDegGE (s - a)"),
283:     "v605429": ("coeff_supported_sys", "medium", "SubstSystem coefficients stay supported below l"),
284:     "w162647": ("exists_not_dvd", "medium", "some coefficient is not divisible by the irreducible F"),
285:     "w613539": ("exists_relPrime", "medium", "exists Q coprime to P with the same degree/support and valuation control (elimination step)"),
286:     # --- Q.M28478 DegreeFactor ---
287:     "w899930": ("wtd_one", "high", "weightedTotalDegree of 1 is 0"),
288:     "w863627": ("wtd_pow", "high", "weightedTotalDegree of a power"),
289:     # --- Q.M31110 Witt subring ---
290:     "v401834": ("coeffScale", "medium", "Witt vector with coefficients x^(p^j) * a_j (teichmuller multiplication made explicit)"),
291:     "w422679": ("map_coeffScale", "medium", "coeffScale commutes with WittVector.map"),
292:     "w822192": ("teichMul_rat", "medium", "teichmuller x * a = coeffScale x a over MvPolynomial over Q"),
293:     "w143144": ("teichMul_int", "medium", "teichmuller x * a = coeffScale x a over MvPolynomial over Z"),
294:     "w313643": ("teichMul", "medium", "teichmuller x * a = coeffScale x a in general"),
295:     "w704070": ("coeff_teichMul", "high", "coefficient of teichmuller x * a"),
296:     "w858464": ("filSubring", "medium", "subring of LaurentPolynomial graded by a Filtration"),
297:     "w241106": ("single_mem_iff", "medium", "monomial membership in filSubring"),
298:     "w479606": ("liftSubring", "medium", "subring of WittVector p S from a subring of S via map subtype"),
299:     "w896215": ("mem_iff_coeffs", "medium", "membership in liftSubring iff all coefficients lie in the subring"),
300:     "w731930": ("shiftWitt", "medium", "teichmuller (T gamma) * (C-mapped Witt vector) in WittVector of LaurentPolynomial"),
301:     "w950618": ("shiftWitt_mem_iff", "medium", "shiftWitt membership iff coefficientwise Filtration membership"),
302:     "w466836": ("map_add_shift", "medium", "shiftWitt preserves addition"),
303:     "w155653": ("map_neg_shift", "medium", "shiftWitt preserves negation"),
304:     "w227787": ("map_mul_shift", "medium", "shiftWitt is graded-multiplicative"),
305:     "v159054": ("truncWitt", "medium", "Witt vector keeping coefficients <= m and zeroing the rest"),
306:     "w127391": ("coeff_truncWitt", "medium", "truncWitt agrees below the cut"),
307:     "w663388": ("shift_mem_of_memI", "medium", "memI implies shifted membership for truncWitt"),
308:     "w245663": ("memI_of_agree", "medium", "memI from shifted membership plus coefficient agreement up to m"),
309:     "w763967": ("truncate_eq_iff", "medium", "truncations agree iff coefficients <= m agree"),
310:     "w078104": ("truncate_eq_of_coeffs", "medium", "coefficient agreement implies truncation agreement"),
311:     "w189529": ("truncate_truncWitt", "medium", "truncate of truncWitt is the truncate"),
312:     "v712382": ("cast_memI", "medium", "memI is invariant under rewriting gamma"),
313:     "w742607": ("teich_memI", "medium", "teichmuller of a grade-gamma element is in memI"),
314:     "w394201": ("coeff_add_at", "medium", "coefficient of a sum at the first index where earlier coeffs vanish"),
315:     "w625388": ("coeff_add_sub_mem", "medium", "coefficient-of-sum error term lies in a subring"),
316:     # --- Q.M38002 local filtration ---
317:     "w251190": ("linear_eval", "medium", "linear-form evaluation formula for multivariate evaluation"),
318:     "w672367": ("poleSubgroup", "low", "additive subgroup of RatFunc k of elements with (X-a)^x denominator control (see definition)"),
319:     "w087482": ("X_sub_C_ne_zero", "high", "X - C a is nonzero in RatFunc k"),
320:     "w513031": ("localFiltration", "medium", "Filtration on RatFunc k at the point a from poleSubgroup"),
321:     "w724722": ("exists_loc", "medium", "the local filtration at a is a Loc with the expected membership/evaluation properties"),
322:     "w179378": ("pow_dvd_coeff", "medium", "tau^(M - weight) divides coefficients under a uniform divisibility hypothesis"),
323:     # --- Q.M54411 Witt basis ---
324:     "w326395": ("vTeich", "high", "V^i (teichmuller x): the i-th Verschiebung basis Witt vector"),
325:     "w109176": ("coeff_vTeich", "high", "coefficients of vTeich are delta at i"),
326:     "w218519": ("coeff_sum_vTeich", "medium", "coefficient of a finite sum of basis vectors below k"),
327:     "w354802": ("truncate_eq_sum", "medium", "truncation equals the sum of basis vectors"),
328:     "w698046": ("frobenius_iterate_teich", "medium", "F^l (teich u) = teich (u^(p^l)) in char p"),
329:     "w943349": ("mul_vTeich", "medium", "product of basis Witt vectors"),
330:     "w422464": ("basis_memR", "medium", "basis Witt vectors lie in memR"),
331:     "w483065": ("memR_of_truncate_eq", "medium", "memR is preserved under truncation agreement"),
332:     "w431641": ("pow_sub_one_memZ", "medium", "a^(p^k) - 1 vanishes in the first k+1 coefficients (Z predicate)"),
333:     "w189424": ("truncate_pow_eq_one", "medium", "truncate (a^(p^m)) = 1 when coeff 0 of a is 1 in char p"),
334:     # --- Q.M97701 eval compat ---
335:     "w695311": ("ev_X", "high", "ev of a variable X v is the v.2 coefficient of z v.1"),
336:     "w968919": ("map_ev", "medium", "algebra maps commute with ev"),
337:     "w732962": ("map_ev_varWitt", "medium", "mapping ev of varWitt gives back z"),
338:     "w285209": ("map_baseChange", "medium", "baseChange commutes with WittVector.map"),
339:     "v252849": ("map_matAct", "medium", "matAct commutes with WittVector.map"),
340:     "w009150": ("map_wittOneSeq", "medium", "wittOneSeq commutes with WittVector.map"),
341:     "w126144": ("map_wittMonomial", "medium", "wittMonomial commutes with WittVector.map"),
342:     "w240270": ("matAct_mul", "high", "matAct is multiplicative in the matrix"),
343:     "v834731": ("matAct_one", "high", "matAct 1 = id"),
344:     "w228837": ("matAct_add", "medium", "matAct is additive in the vector"),
345:     "w323136": ("ev_varWitt", "medium", "ev at varWitt is the identity"),
346:     "w480998": ("ev_eq_of_truncate_eq", "medium", "ev depends only on truncations up to the polynomial degree"),
347:     "w325968": ("truncate_matAct", "medium", "truncations of matAct outputs agree when inputs agree truncated"),
348:     # --- Q.M28486 bounded filtration ---
349:     "w844877": ("boundedFiltration", "high", "constant Filtration from supported {v | v.2 <= m}"),
350:     "w508615": ("mem_bounded_iff", "medium", "membership in boundedFiltration is support in {v.2 <= m}"),
351:     "w528004": ("monotone_bounded", "high", "boundedFiltration is monotone (constant)"),
352:     "w597337": ("algebraMap_mem_bounded", "medium", "algebraMap lands in grade 0 of boundedFiltration"),
353:     "w556221": ("X_mem_bounded", "medium", "X v lies in every grade when v.2 <= m"),
354:     "w031479": ("memI_varSeq", "medium", "the variable sequence Witt vector is in memI for boundedFiltration"),
355:     "w572376": ("memI_monomial", "medium", "wittMonomial of variables is in memI for boundedFiltration"),
356:     "w548073": ("ev_supported", "medium", "ev of matAct sends supported polynomials to supported polynomials"),
357:     "w841167": ("varWitt_supported", "medium", "coefficients of varWitt are supported in {v.2 <= m}"),
358:     "w578063": ("monomial_supported", "medium", "coefficients of wittMonomial of variables are supported"),
359:     "w715886": ("ev_mem_of_memR", "medium", "ev lands in Phi.F s when the Witt inputs are in memR at grade 1"),
360:     "w585280": ("algebraMap_mem_mv", "medium", "algebraMap lands in grade 0 of mvFiltration"),
361:     "w964158": ("memR_varSeq", "medium", "variable sequence is in memR for the pole-weight filtration"),
362:     "w756002": ("memR_monomial", "medium", "wittMonomial of variables is in memR at grade 1 for the pole filtration"),
363:     "w191354": ("memI_neg", "medium", "variable sequence in memI for the negated component filtration"),
364:     "w443048": ("memI_monomial_neg", "medium", "wittMonomial in memI for the negated component filtration"),
365:     "w287211": ("degLE_ev_var", "medium", "ev of matAct at varWitt preserves wtDegLE (w544706 weight)"),
366:     "w839638": ("degLE_ev_monomial", "medium", "ev of matAct at wittMonomial preserves wtDegLE for the pole weight"),
367:     "w845383": ("degGE_transfer", "medium", "wtDegGE transfers between varWitt and monomial substitutions"),
368:     # --- Q.M63624 shift ---
369:     "w365507": ("map_comp_witt", "medium", "WittVector.map composes"),
370:     "w381806": ("map_id_witt", "medium", "WittVector.map of the identity ring hom is the identity"),
371:     "w568395": ("shift_coeff_zero", "high", "constant coefficient of shift i P is P"),
372:     "w976085": ("constCoeff_trans", "medium", "constantCoeff of trans z P is ev z P"),
373:     "w986792": ("trans_comm", "medium", "trans satisfies commT for the shift system"),
374:     "w965998": ("trans_lower", "medium", "trans satisfies rankLower for rankFn"),
375:     "w132420": ("shift_X", "medium", "shift of a variable as a Witt coefficient"),
376:     "w632906": ("coeff_mapC_var", "medium", "coefficient of C-mapped varWitt is C (X (i,j))"),
377:     "w311809": ("teich_supported", "medium", "coefficients of teichmuller X are supported everywhere (trivial bound)"),
378:     "v928440": ("shift_supported", "medium", "coefficients of shift are supported below the variable rank"),
379:     "w011382": ("homogeneousFiltration", "medium", "Filtration on (MvPolynomial)[X] by exact total weight weight + a = x"),
380:     "w286254": ("mem_homogeneous_iff", "medium", "membership in homogeneousFiltration unfolds"),
381:     "w107538": ("derivOfShift", "medium", "derivation given by the coeff-1 part of shift i"),
382:     "w672132": ("apply_derivOfShift", "high", "derivOfShift applies as coeff 1 of shift (rfl lemma)"),
383:     "w330366": ("shift_isSystem", "medium", "the shift family is a SubstSystem (w765952 weight, rankFn rank)"),
384:     # --- Q.M85062 counting ---
385:     "w441847": ("boxEmbed", "medium", "embedding of Fin n x Fin (m+1) into V n"),
386:     "v602423": ("expFinsupp", "medium", "extend a bounded exponent function by zero outside the box"),
387:     "w624309": ("injective_expFinsupp", "high", "expFinsupp is injective"),
388:     "w015062": ("apply_box", "medium", "expFinsupp agrees with the exponent on the box"),
389:     "w862201": ("weight_expFinsupp", "medium", "weight of expFinsupp equals wt"),
390:     "w513030": ("exists_expFinsupp", "medium", "every sufficiently supported finsupp comes from a bounded exponent"),
391:     "w293948": ("exists_expFinsupp_of_mem", "medium", "support elements of a bounded polynomial come from bounded exponents"),
392:     "w683020": ("wt_single", "medium", "wt for singleWt i is the (i,0) exponent"),
393:     "w680238": ("wt_pow_eq_sum", "medium", "wt for powWt is the sum over components"),
394:     "w408529": ("degLE_monomial", "medium", "monomial at expFinsupp a has wtDegLE its wt"),
395:     "v185148": ("polyOf", "medium", "polynomial assembled from a finitely supported exponent function"),
396:     "w241109": ("coeff_polyOf", "medium", "coefficients of polyOf"),
397:     "w284890": ("polyOf_ne_zero", "medium", "polyOf of a nonzero finitely supported function is nonzero"),
398:     "w087870": ("polyOf_supported", "medium", "polyOf is supported in the box"),
399:     "w580403": ("coeff_map_polyOf", "medium", "coefficients of an algebra map applied to polyOf"),
400:     "w714813": ("ltType", "low", "sigma type of exponents with component wt < l*T (constraint index type 1)"),
401:     "w088129": ("gtType", "low", "sigma type of exponents with component wt > (l+c)*T (constraint index type 2)"),
402:     "w523937": ("midType", "low", "sigma type of exponents with the mixed lower/upper conditions (constraint index type 3)"),
403:     "w895908": ("constraintType", "low", "sum of the three constraint index types"),
404:     "v152324": ("matrixCoeffOf", "medium", "matrix coefficient extraction indexed by constraintType"),
405:     "v200928": ("tsum_subtype_wtSeries", "medium", "wtSeries as a tsum over a subtype"),
406:     "w990455": ("tsum_constraint", "medium", "tsum over Option x constraintType splits into the three series"),
407:     "w648972": ("weight_le_of_ne_zero", "medium", "nonzero matrix coefficients force the constraint weight bound"),
408:     "w920545": ("degLE_ev_polyOf", "medium", "ev of polyOf has wtDegLE ((l+c) T) in each component under vanishing"),
409:     "w478423": ("degGE_ev_polyOf", "medium", "ev of polyOf has wtDegGE (l T) in each component under vanishing"),
410:     "w195994": ("pole_ev_polyOf", "medium", "ev of polyOf has wtDegLE for the pole weight under vanishing"),
411:     "w019377": ("exists_goodPoly", "medium", "exists a GoodPoly for every matrix family (capstone existence)"),
412:     # --- Q.M63779 pole weight ---
413:     "w585824": ("shiftedWt", "medium", "poleWt minus the e-weighted singleWt sum, an integer weight"),
414:     "w495409": ("weight_shiftedWt", "medium", "Finsupp.weight of shiftedWt splits accordingly"),
415:     "w559643": ("apply_zero_shiftedWt", "medium", "shiftedWt at (i,0) is -(e i)"),
416:     "w558899": ("apply_ne_zero_shiftedWt", "medium", "shiftedWt at v.2 != 0 is poleWt"),
417:     # --- Q.M43683 truncate pow ---
418:     "w114204": ("coeff_zero_pow", "medium", "0-th coefficient of a power"),
419:     "w282287": ("truncate_pow_mod", "medium", "truncation of v^a depends only on a mod p^m when coeff 0 is 1"),
420:     "w395379": ("wittOneSeq_coeff", "medium", "wittOneSeq of the coefficients of a is a itself in the unit case"),
421:     "w345638": ("exists_truncate_monomial", "medium", "Loc hypotheses give a Witt monomial matching Z^e * S + eta truncated (see statement)"),
422:     # --- Q.M62093 rename ---
423:     "w890324": ("exists_rename", "medium", "a wtDegLE D polynomial in V n variables descends to Fin n variables of totalDegree <= D"),
424:     # --- Q.M77866 ---
425:     "w137133": ("exists_H", "medium", "exists D/H with wtDegLE D and constantCoeff (tau H) = 0 control (see statement)"),
426:     # --- Q.M09019 nu ---
427:     "w435533": ("mul_le", "medium", "phi (F * G) <= 2^(a+b) from individual bounds"),
428:     "w332089": ("ind_le", "medium", "phi of the equality indicator <= 2^(r * d)"),
429:     "w867326": ("quad_nonneg", "low", "a positivity hypothesis on a linear form L yields a quadratic-form inequality (see statement)"),
430:     "w441147": ("exists_attained", "medium", "nu' is attained at some J"),
431:     "w269053": ("nu'_le", "medium", "nu' <= any admissible J"),
432:     "w234898": ("nu'_subadditive", "medium", "nu' T is a Subadditive seminorm"),
433:     "v757872": ("bound_exists", "medium", "domination by all multiplicative phi gives a bound J <= 2^m after prodPow (see statement)"),
434:     # --- Q.M04940 eqLog ---
435:     "v482476": ("eqInd", "high", "indicator that x is constant on the finset Q"),
436:     "w648733": ("eqLog", "medium", "log2 of phi of the Bool equality indicator on Q"),
437:     "w061898": ("card_mono_eq", "medium", "phi of eqInd is monotone in card X"),
438:     "w539664": ("pow_eq_eqInd", "medium", "phi of eqInd for Fin n -> X is the n-th power"),
439:     "w120084": ("one_le_eqInd", "medium", "1 <= phi of eqInd for nonempty X"),
440:     "w152126": ("eqLog_nonneg", "medium", "0 <= eqLog"),
441:     "w395061": ("bool_eq_eqLog", "medium", "phi for Bool is 2^eqLog"),
442:     "w074377": ("card_pow_eqLog", "medium", "phi for X is (card X)^eqLog"),
443:     "w422012": ("eqLog_triple", "medium", "eqLog on {u,v,w} equals g phi u v w"),
444:     "w693851": ("eqLog_pair", "medium", "eqLog on {u,v} equals d phi u v"),
445:     "w442551": ("eqInd_insert", "medium", "eqInd on insert c Q factors by the equality indicator at a in Q"),
446:     "w773472": ("eqLog_insert_le", "medium", "eqLog on insert is at most d plus eqLog"),
447:     "w413055": ("sum_eqInd", "medium", "sum of subordinate kernels is subordinate via eqInd on univ"),
448:     "w938821": ("exists_equiv_sumType", "medium", "an equiv Fin i + Fin j ~= Fin k respecting a subset B exists"),
449:     "w791556": ("prod_eq_sum_subsets", "medium", "product of sums expanded over subsets (Sub)"),
450:     "w623605": ("prod_split", "medium", "product over a subset splits along an equiv"),
451:     "w428327": ("nonempty_sub", "medium", "Sub k j is nonempty for j <= k"),
452:     "w608946": ("add_le_eqLog", "medium", "phi (F + G) <= 2^(eqLog univ + A)"),
453:     "w862949": ("fourKernel", "medium", "four-variable kernel from F evaluated at the a,b,c,e coordinates"),
454:     "w650692": ("fourKernel_shift_le", "medium", "phi of fourKernel shifted is bounded by 2^(r * d) times phi"),
455:     # --- Q.M11302 Base ---
456:     "w853519": ("closure_exists", "medium", "closed-set membership extends to closure points via ultrafilter limits"),
457:     "w799273": ("closure_le", "medium", "inequalities on Base persist to closure points"),
458:     "w883780": ("triangle_closure", "medium", "triangle inequality on closure(Base)"),
459:     # --- Q.M76212 ---
460:     "w862831": ("card_levelSet_le", "medium", "card of levelSet <= 2^(6k) when m <= k*k"),
461:     "w624431": ("pow_card_le", "medium", "card^k <= card of the scaled levelSet"),
462:     "w127987": ("exists_exponent", "medium", "sharp exponent c for levelSet cardinalities (see statement)"),
463:     "w165290": ("keyIneq", "low", "the key quadratic inequality predicate for d (see definition)"),
464:     "w280841": ("keyIneq_of_multiplicative", "low", "keyIneq holds for d phi of a Multiplicative phi"),
465:     "w222408": ("keyIneq_of_spec", "low", "keyIneq at theta=1 holds for Spec distances"),
466:     "v088713": ("parallelogram", "high", "parallelogram law for the norm-like N from a Spec"),
467:     # --- Q.M64183 marginal / CAT ---
468:     "w391106": ("marginal", "medium", "sum over J-assignments of a kernel on V+J, restricted to V"),
469:     "w384715": ("restrictV", "medium", "restrict a kernel on V to its V part (ignoring J)"),
470:     "w203323": ("subord_marginal", "medium", "subordination is preserved by marginalization for a suitable factor"),
471:     "w608023": ("marginal_pairProd", "medium", "marginal of a pairProd kernel formula"),
472:     "w789233": ("pairProd_marginal", "medium", "marginal commutes with pairProd (restrictV factor)"),
473:     "w608327": ("line_ineq", "low", "CAT-style inequality along an isometric line (see statement)"),
474:     "w411689": ("quad_ineq", "low", "four-point inequality for a Spec distance (see statement)"),
475:     # --- Q.M92097 ---
476:     # --- Q.Perm cluster ---
477:     "w153461": ("dependsLE", "medium", "phi depends on at most A coordinates (a finset of size <= A)"),
478:     "v224196": ("dependsLE_combine", "medium", "combining two coordinate-dependent functions adds the bounds"),
479:     "w150855": ("pow_le_pow_of_ge_two", "medium", "z>=2: c <= c' -> z^c <= z^c'"),
480:     "w647501": ("add_le_pow", "medium", "a + b <= z^(c+c'+1) from a <= z^c, b <= z^c'"),
481:     "w029762": ("mul_le_pow", "medium", "a * b <= z^(c+c')"),
482:     "w138570": ("le_pow_self", "medium", "a <= z^a for z >= 2"),
483:     "w943200": ("cardPowLE", "medium", "card iota <= z^c"),
484:     "w703454": ("of_ind_ne_zero", "medium", "ind p != 0 implies p"),
485:     "w265480": ("agreeBelow", "low", "two encodings agree on indices j < n p (see definition)"),
486:     "v479324": ("Config", "medium", "configuration record (s, A, S, enc, hs) for the counting bounds"),
487:     "v115716": ("boundFn", "medium", "Gamma-bound 2^c * (S + z^c)"),
488:     "v638756": ("pow_two_mono", "medium", "2^c is monotone in c"),
489:     "w813017": ("boundFn_mono", "medium", "boundFn is monotone in c"),
490:     "w678616": ("le_boundFn", "medium", "z^c <= boundFn c"),
491:     "w977174": ("mul_le_boundFn", "medium", "n * boundFn c <= boundFn (n + c)"),
492:     "w962835": ("add_le_boundFn", "medium", "sum of two bounded quantities is bounded at 2+(c+c')"),
493:     "v204373": ("paramCost", "low", "cost of a parameter tuple: 0 if the two bools agree else the nat component"),
494:     "w855738": ("permCond", "medium", "cond b (pi k) id as a function X -> X"),
495:     "w576120": ("injective_permCond", "medium", "permCond is injective"),
496:     "w300727": ("exists_coloring", "medium", "coloring of X with > 2|D| colors moving no pi-image to the same color"),
497:     "w096863": ("count_le", "medium", "counting functions determined by two coordinate values"),
498:     "w567389": ("sum_sq_le", "medium", "Cauchy-Schwarz for a restricted sum"),
499:     "w263462": ("mul_add_one_le", "medium", "a < b -> a*K+1 <= b*(K+1) arithmetic"),
500:     "w084172": ("labelType", "low", "abbrev (Bool x D x D) + E, a label type for the permutation encoding"),
501:     "w161820": ("quadType", "low", "abbrev D x D x D x E, a quadruple type for the encoding"),
502:     "w050441": ("tripleType", "low", "subtype of triples excluding the left-and-right inl case"),
503:     "v994369": ("falseEmbed", "low", "embed a quadruple as a false-triple record"),
504:     "v357555": ("trueEmbed", "low", "embed a quadruple as a true-triple record"),
505:     "w776957": ("bijective_elim", "medium", "the combined elim map from triples/quads to records is bijective"),
506:     "w169351": ("swapPair", "low", "swap the two D components of an inl label when the boolean is true"),
507:     "w028786": ("swapPair_involutive", "medium", "swapPair applied twice is the identity"),
508:     "w160969": ("swapPair_inr", "medium", "swapPair fixes inr labels"),
509:     "w649824": ("swapTriple", "low", "swap components of a triple record by two booleans"),
510:     "w553947": ("involutive_swapTriple", "medium", "the boolean-parametrized swapTriple family is involutive"),
511:     "v075571": ("labelPerm", "low", "permutation of X assigned to a label (inl (b,t,u) |-> pi t, inr |-> 1)"),
512:     "w733344": ("labelsOf", "low", "the four labels of a quadruple as Fin 4 -> labelType"),
513:     "v424036": ("permsOf", "low", "the four permutations of a quadruple as Fin 4 -> Perm X"),
514:     "w356495": ("choicePerm", "low", "boolean choice of permutation from a triple/quad record"),
515:     "w313531": ("prodPerm", "medium", "product permutation on X' x H conjugated by eps"),
516:     "w213217": ("apply_prodPerm", "medium", "prodPerm applies componentwise under eps"),
517:     "w000517": ("portChoice", "low", "choose between a port image and a default hole by a boolean"),
518:     "w145145": ("fiberPerms", "medium", "centralizer of second-factor translations: fiber-preserving permutations up to translation"),
519:     "w724078": ("mem_fiberPerms_iff", "medium", "characterization of fiberPerms by sigma and a translation cocycle v"),
520:     "v735472": ("fiberDecomp", "medium", "pi decomposes over <= n fibers times a cube v188849 s"),
521:     "w381272": ("linearSeparator", "medium", "a linear map cube f -> cube s separating two labelings (see statement)"),
522:     # --- Q.M01956 / M87013 sorting ---
523:     "w085452": ("cmpStep", "high", "one comparator step: min or max with the shifted point according to a bit"),
524:     "v424760": ("sorts", "medium", "a comparator list sorts it w.r.t. key, recursively (see definition)"),
525:     "w331293": ("sortingExists", "high", "exists a sorting comparator list of length <= (u+1)^2 for every key (see statement)"),
526:     "w359194": ("comparatorList", "high", "abbrev List (Cube u x Fin u)"),
527:     "v015092": ("consBit", "medium", "Fin.cons b p embedding Cube u into Cube (u+1)"),
528:     "v908000": ("pairList", "low", "recursive comparator list: head step then lift of the previous (see definition)"),
529:     "v563531": ("sortList", "medium", "recursive comparator list lift prev ++ head :: lift pairList (see definition)"),
530:     "w564904": ("mergeList", "low", "recursive comparator list: head step then lift (see definition)"),
531:     "w031918": ("consBit_add", "medium", "consBit is additive in the bit and the tail"),
532:     "w790632": ("consBitCases", "medium", "cases on a cube point by its head bit"),
533:     "w331700": ("val_cons_zero", "medium", "val of consBit 0 p is val p"),
534:     "w117370": ("val_cons_one", "medium", "val of consBit 1 p is 2^u + val p"),
535:     "w542374": ("one_add_one_eq_zero", "high", "1 + 1 = 0 in ZMod 2"),
536:     "v511997": ("val_add_one", "medium", "val (p+1) + val p + 1 = 2^u (complement formula)"),
537:     "v767216": ("val_zero", "high", "val 0 = 0"),
538:     "v872073": ("runList", "medium", "run a comparator list stepwise on an assignment"),
539:     "w856995": ("runList_append", "medium", "running an appended list composes"),
540:     "w388253": ("sorts_of_append", "medium", "sorting for an appended list restricts to the tail list"),
541:     "w978155": ("step_lift", "medium", "a lifted comparator step commutes with restriction to a half-cube"),
542:     "w408985": ("runList_lift", "medium", "running a lifted list restricts to running the original list on each half"),
543:     "w130096": ("sorts_lift", "medium", "sorting for a lifted list restricts to each half"),
544:     "w938564": ("step_cons_zero", "medium", "the head comparator on the 0-half is a min"),
545:     "w586911": ("step_cons_one", "medium", "the head comparator on the 1-half is a max"),
546:     "w215911": ("step_exists", "medium", "a comparator step value is attained by the original assignment"),
547:     "w398905": ("runList_exists", "medium", "a runList value is attained by the original assignment"),
548:     "w408806": ("exists_runList_eq", "medium", "for all-ones comparator lists every value is attained after running"),
549:     "v510295": ("valMono", "medium", "assignment is monotone w.r.t. the numeric value val on the cube"),
550:     "w656522": ("levelInterval", "medium", "upper level sets are val-intervals or complements of val-intervals"),
551:     "v769418": ("valMono_lift", "medium", "lifting a list preserves valMono under the level-interval hypothesis"),
552:     "w593386": ("valMono_pairList", "medium", "pairList turns levelInterval assignments into valMono assignments"),
553:     "w668957": ("exists_threshold", "medium", "valMono level sets are thresholds {p | a <= val p}"),
554:     "w099859": ("valMono_sortList", "medium", "sortList makes every assignment valMono"),
555:     "w660711": ("key_inj_of_merge", "medium", "under valMono and sorting, key-equal points are equal after mergeList"),
556:     "w178139": ("sorting_proved", "medium", "the comparator-list construction proves sortingExists"),
557:     # --- Q.M492? misc kernel ---
558:     "w689352": ("ind_eq_zero_of_not", "medium", "ind p = 0 when p fails"),
559:     "w775305": ("walsh_orthogonal", "high", "Walsh orthogonality over R: sum = 2^k * ind (x = y)"),
560:     "w849168": ("walsh_zero", "medium", "walsh at 0 is constantly 1"),
561:     "v715385": ("fourier_expansion", "medium", "every function on the cube is a Walsh expansion"),
562:     "w083519": ("exists_shifts_bound", "medium", "exists many shifts g with uniformly small Walsh sums (see statement)"),
563:     "v488620": ("natCast_pow_two", "medium", "((2^k : Nat) : Real) = 2^(k : Real)"),
564:     # --- Q.M592? Base/seminorm misc ---
565:     # --- Q.FinField tail ---
566:     "v857391": ("rankOf", "medium", "rank of j among S under the Fin enumeration: #{i | S i and enum i < enum j}"),
567:     "w860225": ("rankOf_lt", "medium", "rankOf of an S element is < the count of S"),
568:     "w830890": ("walkStatement", "low", "the walk/sampling statement proved at the end of Q (see definition)"),
569:     "v027222": ("exists_sampling_shifts", "medium", "shifts g on the cube approximate averages with variance <= 9/16 sum f^2"),
570:     "w882565": ("exists_walk", "medium", "iterated walk bound from a one-step sampling hypothesis (see statement)"),
571:     "v132757": ("main_walk", "medium", "the walk statement w830890 is proved (final Q theorem)"),
572:     # --- misc unique ---
573:     "w876644": ("reindex", "medium", "dependsOne is closed under reindexing the coordinate type"),
574:     "v740925": ("dite", "medium", "dependsOne is closed under dependent if on a proposition"),
575:     "v906890": ("zero_grade", "medium", "every polynomial has wtDegGE 0"),
[Output truncated. Continue reading with offset: 576]

**Tool: read**

**Input:**
```json
{
  "path": "tools/extract_anchors.py"
}
```

Read file tools/extract_anchors.py, lines 1-306
1: #!/usr/bin/env python3
2: """Harvest rfl ground-truth anchors from Statements/*Proved*.lean files.
3: 
4: An anchor is an equality  @<Readable.Full.Path> = @_root_.<obfuscated.path>
5: (430 of 431 occurrences drop exactly the leading statement-root component of
6: the readable path, so suffix alignment is used; see index/anchors_summary.md).
7: 
8: Outputs (merging into, never wholesale deleting, curated maps):
9:   index/anchors.json          every occurrence, with file + line
10:   index/anchors_summary.md    counts, conflicts, preserved leaves
11:   maps/namespaces.json        seeded prefix-path mappings (confidence exact unless contested)
12:   maps/symbols.json           seeded leaf mappings (confidence exact unless contested)
13:   index/repo.sqlite           anchors table refreshed (if the DB already exists)
14: 
15: Merge rule: pre-existing entries whose source is not 'anchor'/'seed' are kept
16: and reported as conflicts instead of being overwritten.
17: """
18: from __future__ import annotations
19: 
20: import json
21: import re
22: import sqlite3
23: import sys
24: from collections import Counter, defaultdict
25: from pathlib import Path
26: 
27: ROOT = Path(__file__).resolve().parent.parent
28: ARITH = ROOT / "Arithmetic"
29: INDEX = ROOT / "index"
30: MAPS = ROOT / "maps"
31: DB_PATH = INDEX / "repo.sqlite"
32: 
33: PAIR_RE = re.compile(
34:     r"@?([A-Z][A-Za-z0-9_']*(?:\.[A-Za-z0-9_']+)+)\s*=\s*@?(?:_root_\.)?\(?([vw]\d{6}(?:\.[A-Za-z0-9_']+)+)\)?"
35: )
36: OBF_LEAF_RE = re.compile(r"[vw]\d{6}")
37: 
38: 
39: def load_json(path: Path) -> dict:
40:     if path.exists():
41:         return json.loads(path.read_text())
42:     return {}
43: 
44: 
45: def dump_json(path: Path, obj) -> None:
46:     path.write_text(json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False) + "\n")
47: 
48: 
49: def main() -> int:
50:     INDEX.mkdir(parents=True, exist_ok=True)
51:     MAPS.mkdir(parents=True, exist_ok=True)
52:     proved = sorted(ARITH.glob("*/src/Statements/*Proved*.lean"))
53:     occurrences = []
54:     for f in proved:
55:         project = f.relative_to(ARITH).parts[0]
56:         rel_to_src = f.relative_to(ARITH / project / "src")
57:         text = f.read_text()
58:         for m in PAIR_RE.finditer(text):
59:             readable, obf = m.group(1), m.group(2)
60:             line_no = text.count("\n", 0, m.start()) + 1
61:             rcomps, ocomps = readable.split("."), obf.split(".")
62:             # Drop the statement root when the readable path is one component
63:             # longer (the overwhelmingly common case); keep it otherwise.
64:             suffix = rcomps[1:] if len(rcomps) > len(ocomps) else rcomps
65:             occurrences.append(
66:                 {
67:                     "readable": readable,
68:                     "readable_suffix": ".".join(suffix),
69:                     "obfuscated": obf,
70:                     "project": project,
71:                     "file": str(rel_to_src).replace("\\", "/"),
72:                     "line_no": line_no,
73:                 }
74:             )
75:     print(f"anchor occurrences: {len(occurrences)} in {len(proved)} Proved files")
76: 
77:     # ---- aggregate mappings ----
78:     leaf_map: dict[str, set[str]] = defaultdict(set)          # obf leaf -> readable leaves (suffix-aligned)
79:     leaf_full_examples: dict[str, set[str]] = defaultdict(set)
80:     prefix_map: dict[str, set[str]] = defaultdict(set)        # obf prefix path -> readable prefix path
81:     prefix_examples: dict[str, set[str]] = defaultdict(set)
82:     full_map: dict[str, set[str]] = defaultdict(set)          # obf full -> readable suffix full
83:     root_counts: Counter = Counter()
84:     preserved: dict[str, set[str]] = defaultdict(set)         # non-obf leaf -> readable leaves
85:     comp_ns: dict[str, set[str]] = defaultdict(set)           # obf component in namespace position -> readable names
86:     lengths: Counter = Counter()
87:     for occ in occurrences:
88:         rcomps = occ["readable_suffix"].split(".")
89:         ocomps = occ["obfuscated"].split(".")
90:         lengths[len(occ["readable"].split(".")) - len(ocomps)] += 1
91:         root_counts[ocomps[0]] += 1
92:         full_map[occ["obfuscated"]].add(occ["readable_suffix"])
93:         aligned = min(len(rcomps), len(ocomps))
94:         for i in range(1, aligned + 1):
95:             oc, rc = ocomps[-i], rcomps[-i]
96:             if i > 1:
97:                 # proper namespace prefixes only (i == 1 would be the full symbol path)
98:                 obf_prefix = ".".join(ocomps[: len(ocomps) - i + 1])
99:                 read_prefix = ".".join(rcomps[: len(rcomps) - i + 1])
100:                 prefix_map[obf_prefix].add(read_prefix)
101:                 prefix_examples[obf_prefix].add(f"{occ['readable']} = {occ['obfuscated']}")
102:                 if OBF_LEAF_RE.fullmatch(oc):
103:                     comp_ns[oc].add(rc)
104:             if i == 1:
105:                 if OBF_LEAF_RE.fullmatch(oc):
106:                     leaf_map[oc].add(rc)
107:                     leaf_full_examples[oc].add(f"{occ['readable']} = {occ['obfuscated']}")
108:                 else:
109:                     preserved[oc].add(rc)
110: 
111:     leaf_conflicts = {k: sorted(v) for k, v in leaf_map.items() if len(v) > 1}
112:     # Role conflicts: same id is a different readable name in namespace position vs leaf position.
113:     role_conflicts = {
114:         k: {"leaf": sorted(v), "namespace": sorted(comp_ns[k])}
115:         for k, v in leaf_map.items()
116:         if comp_ns.get(k) and set(comp_ns[k]) != set(v)
117:     }
118:     prefix_conflicts = {k: sorted(v) for k, v in prefix_map.items() if len(v) > 1}
119:     full_conflicts = {k: sorted(v) for k, v in full_map.items() if len(v) > 1}
120:     print(f"leaf conflicts: {leaf_conflicts}")
121:     print(f"role conflicts (leaf vs namespace name): {role_conflicts}")
122:     print(f"prefix conflicts: {len(prefix_conflicts)} {sorted(prefix_conflicts)[:10]}")
123:     print(f"full-path conflicts (after dropping statement root): {len(full_conflicts)}")
124: 
125:     # ---- optional declaration lookup for kinds ----
126:     kind_by_full: dict[str, str] = {}
127:     decl_modules_by_full: dict[str, set[str]] = defaultdict(set)
128:     if DB_PATH.exists():
129:         con = sqlite3.connect(DB_PATH)
130:         try:
131:             for full, kind, mod in con.execute(
132:                 "SELECT full_name, kind, defined_in_module FROM declarations"
133:             ):
134:                 kind_by_full.setdefault(full, kind)
135:                 decl_modules_by_full[full].add(mod)
136:         except sqlite3.Error as e:
137:             print(f"warning: sqlite lookup failed: {e}", file=sys.stderr)
138:         con.close()
139:     else:
140:         print("warning: index/repo.sqlite not found; symbol kinds left unset (run build_index.py first)")
141: 
142:     # ---- seed namespaces.json ----
143:     namespaces = load_json(MAPS / "namespaces.json")
144:     # Drop stale anchor-sourced keys no longer produced (curated entries survive).
145:     namespaces = {
146:         k: v for k, v in namespaces.items()
147:         if not (isinstance(v, dict) and v.get("source") == "anchor" and k not in prefix_map)
148:     }
149:     kept_conflicts = []
150:     for obf_prefix in sorted(prefix_map):
151:         readable_options = sorted(prefix_map[obf_prefix])
152:         existing = namespaces.get(obf_prefix)
153:         if existing and existing.get("source") not in ("anchor", "seed", None):
154:             kept_conflicts.append(f"namespaces {obf_prefix}: kept curated {existing.get('name')!r} over anchor {readable_options}")
155:             continue
156:         examples = sorted(prefix_examples[obf_prefix])
157:         entry = {
158:             "name": readable_options[0] if len(readable_options) == 1 else readable_options,
159:             "confidence": "exact" if len(readable_options) == 1 else "medium",
160:             "source": "anchor",
161:             "notes": f"Suffix-aligned anchor prefix; e.g. {examples[0]}"
162:             + (f"; contested alternatives: {readable_options[1:]}" if len(readable_options) > 1 else ""),
163:         }
164:         if len(readable_options) > 1:
165:             entry["alternatives"] = readable_options
166:         namespaces[obf_prefix] = entry
167: 
168:     # ---- seed symbols.json ----
169:     symbols = load_json(MAPS / "symbols.json")
170:     symbols = {
171:         k: v for k, v in symbols.items()
172:         if not (isinstance(v, dict) and v.get("source") == "anchor" and k not in leaf_map)
173:     }
174:     # primary namespace + kinds per leaf from anchors/DB
175:     leaf_namespaces: dict[str, Counter] = defaultdict(Counter)
176:     leaf_kinds: dict[str, Counter] = defaultdict(Counter)
177:     leaf_modules: dict[str, set[str]] = defaultdict(set)
178:     for occ in occurrences:
179:         ocomps = occ["obfuscated"].split(".")
180:         leaf = ocomps[-1]
181:         if not OBF_LEAF_RE.fullmatch(leaf):
182:             continue
183:         leaf_namespaces[leaf][".".join(ocomps[:-1])] += 1
184:         if occ["obfuscated"] in kind_by_full:
185:             leaf_kinds[leaf][kind_by_full[occ["obfuscated"]]] += 1
186:         leaf_modules[leaf] |= decl_modules_by_full.get(occ["obfuscated"], set())
187:     for leaf in sorted(leaf_map):
188:         existing = symbols.get(leaf)
189:         if existing and existing.get("source") not in ("anchor", "seed", None):
190:             kept_conflicts.append(f"symbols {leaf}: kept curated {existing.get('name')!r} over anchor {sorted(leaf_map[leaf])}")
191:             continue
192:         options = sorted(leaf_map[leaf])
193:         role = role_conflicts.get(leaf)
194:         ns_counter = leaf_namespaces.get(leaf, Counter())
195:         primary_ns = ns_counter.most_common(1)[0][0] if ns_counter else ""
196:         kind_counter = leaf_kinds.get(leaf, Counter())
197:         entry = {
198:             "name": options[0] if len(options) == 1 else options,
199:             "kind": kind_counter.most_common(1)[0][0] if kind_counter else None,
200:             "namespace": primary_ns,
201:             "namespaces": sorted(ns_counter),
202:             "defined_in": sorted(leaf_modules.get(leaf, set()))[:1],
203:             "confidence": "exact" if len(options) == 1 and not role else "medium",
204:             "source": "anchor",
205:             "notes": "Leaf mapping from rfl anchors; leaf ids are reused across namespaces, "
206:             "so `namespaces` lists every anchored enclosing namespace and `namespace` is the most frequent. "
207:             f"e.g. {sorted(leaf_full_examples[leaf])[0]}"
208:             + (
209:                 f" ROLE-CONTESTED: as a namespace component this id is {role['namespace']}, "
210:                 "as a leaf it is the name(s) above; path-keyed mappings in namespaces.json/anchors.json disambiguate."
211:                 if role else ""
212:             ),
213:         }
214:         alternatives = list(options)
215:         if role:
216:             alternatives += [f"namespace:{x}" for x in role["namespace"] if x not in options]
217:         if len(alternatives) > 1:
218:             entry["alternatives"] = alternatives
219:         symbols[leaf] = entry
220: 
221:     # modules.json: ensure exists (filled in Phase 2+)
222:     modules_path = MAPS / "modules.json"
223:     modules = load_json(modules_path)
224:     dump_json(modules_path, modules)
225: 
226:     dump_json(MAPS / "namespaces.json", namespaces)
227:     dump_json(MAPS / "symbols.json", symbols)
228:     dump_json(INDEX / "anchors.json", occurrences)
229: 
230:     # ---- refresh sqlite anchors table ----
231:     if DB_PATH.exists():
232:         con = sqlite3.connect(DB_PATH)
233:         con.execute("DROP TABLE IF EXISTS anchors")
234:         con.execute(
235:             "CREATE TABLE anchors(readable TEXT, readable_suffix TEXT, obfuscated TEXT, "
236:             "project TEXT, file TEXT, line_no INTEGER)"
237:         )
238:         con.executemany(
239:             "INSERT INTO anchors VALUES (?,?,?,?,?,?)",
240:             [(o["readable"], o["readable_suffix"], o["obfuscated"], o["project"], o["file"], o["line_no"]) for o in occurrences],
241:         )
242:         con.commit()
243:         con.close()
244: 
245:     # ---- summary report ----
246:     uniq = {(o["readable_suffix"], o["obfuscated"]) for o in occurrences}
247:     lines = [
248:         "# Anchor summary",
249:         "",
250:         f"- Proved files: {len(proved)}",
251:         f"- Anchor occurrences: {len(occurrences)} ({len(uniq)} unique (readable-suffix, obfuscated) pairs)",
252:         f"- Readable-minus-obfuscated component count: {dict(sorted(lengths.items()))}",
253:         f"- Obfuscated roots: {root_counts.most_common()}",
254:         f"- Leaf mappings seeded: {len(leaf_map)}; contested leaves: {len(leaf_conflicts)}",
255:         f"- Prefix-path mappings seeded: {len(prefix_map)}; contested prefixes: {len(prefix_conflicts)}",
256:         f"- Full-path conflicts after dropping statement root: {len(full_conflicts)}",
257:         "",
258:         "## Contested leaves (same obfuscated leaf, different readable leaves)",
259:         "",
260:     ]
261:     if leaf_conflicts:
262:         for k in sorted(leaf_conflicts):
263:             lines.append(f"- `{k}` → {leaf_conflicts[k]} (examples: {sorted(leaf_full_examples[k])[:4]})")
264:     else:
265:         lines.append("- none")
266:     lines += ["", "## Contested prefixes", ""]
267:     if prefix_conflicts:
268:         for k in sorted(prefix_conflicts):
269:             lines.append(f"- `{k}` → {prefix_conflicts[k]}")
270:     else:
271:         lines.append("- none")
272:     lines += ["", "## Role-contested ids (leaf name differs from namespace-component name)", ""]
273:     if role_conflicts:
274:         for k in sorted(role_conflicts):
275:             lines.append(f"- `{k}`: leaf {role_conflicts[k]['leaf']}, namespace component {role_conflicts[k]['namespace']}")
276:     else:
277:         lines.append("- none")
278:     lines += ["", "## Preserved (non-obfuscated) leaves in anchors", ""]
279:     for k in sorted(preserved):
280:         lines.append(f"- `{k}` → {sorted(preserved[k])}")
281:     lines += ["", "## Interpretation", "",
282:               "Suffix alignment (dropping the leading statement-root component) is exact for every",
283:               "occurrence except `ExtendedRiemannHypothesis.Statement = w920300.w740790`, where the",
284:               "lengths are equal and the root component itself aligns. Full obfuscated paths map to a",
285:               "unique readable suffix in all cases after that drop except `w439130.w330191`",
286:               "(`Arithmetic.cRel` vs `Arithmetic.kappa1`). Leaf ids are reused across",
287:               "namespaces (e.g. `w186652` = `Ground` under two different parents). One leaf is contested",
288:               "as a leaf (`w330191`: `cRel` vs `kappa1`), and two ids are role-contested (`v992012`: leaf",
289:               "`Bounded` vs namespace `BoundedDegree`; `v819083`: leaf `Points` vs namespace `PointBounds`):",
290:               "full-path mappings remain exact even where the bare leaf/component is contested, so",
291:               "path-keyed `maps/namespaces.json` entries are authoritative over leaf-keyed",
292:               "`maps/symbols.json` entries for those ids, and a future renamer must disambiguate them by",
293:               "full path / position, not by leaf alone.",
294:               ]
295:     if kept_conflicts:
296:         lines += ["", "## Kept curated entries (not overwritten)", ""]
297:         lines += [f"- {c}" for c in kept_conflicts]
298:     (INDEX / "anchors_summary.md").write_text("\n".join(lines) + "\n")
299:     print(f"wrote maps/namespaces.json ({len(namespaces)}), maps/symbols.json ({len(symbols)}), index/anchors.json")
300:     for c in kept_conflicts:
301:         print(f"  kept: {c}")
302:     return 0
303: 
304: 
305: if __name__ == "__main__":
306:     sys.exit(main())

**Tool: read**

**Input:**
```json
{
  "path": "index/namespace_hierarchy.md"
}
```

Read file index/namespace_hierarchy.md, lines 1-547
1: # Namespace hierarchy (depth ≤ 3)
2: 
3: Counts are distinct variants in which the namespace appears (explicit `namespace` or as a
4: prefix of a declaration's enclosing namespace); projects = project-mask popcount.
5: 
6: - `w439130` — variants 14088, instances 38211, projects 14, e.g. `P/M00009.lean`
7:   - `w439130.w611278` — variants 1871, instances 4353, projects 8, e.g. `P/M00043.lean`
8:     - `w439130.w611278.w960669` — variants 168, instances 337, projects 3, e.g. `P/M00630.lean`
9:     - `w439130.w611278.Dual` — variants 154, instances 308, projects 2, e.g. `P/M00614.lean`
10:     - `w439130.w611278.w681870` — variants 111, instances 227, projects 3, e.g. `P/M00119.lean`
11:     - `w439130.w611278.w561494` — variants 87, instances 166, projects 2, e.g. `P/M00393.lean`
12:     - `w439130.w611278.v160468` — variants 70, instances 152, projects 4, e.g. `P/M01746.lean`
13:     - `w439130.w611278.w808686` — variants 56, instances 114, projects 4, e.g. `P/M00185.lean`
14:     - `w439130.w611278.v274497` — variants 52, instances 52, projects 1, e.g. `P/M02838.lean`
15:     - `w439130.w611278.w141474` — variants 52, instances 104, projects 2, e.g. `P/M00647.lean`
16:     - `w439130.w611278.w732448` — variants 49, instances 49, projects 1, e.g. `P/M00430.lean`
17:     - `w439130.w611278.v100749` — variants 42, instances 94, projects 4, e.g. `P/M00354.lean`
18:     - `w439130.w611278.v276569` — variants 34, instances 104, projects 4, e.g. `P/M01752.lean`
19:     - `w439130.w611278.w451509` — variants 26, instances 52, projects 2, e.g. `P/M05379.lean`
20:     - `w439130.w611278.v281166` — variants 18, instances 53, projects 3, e.g. `P/M01707.lean`
21:     - `w439130.w611278.w960567` — variants 14, instances 33, projects 4, e.g. `P/M01867.lean`
22:     - `w439130.w611278.w864268` — variants 9, instances 24, projects 4, e.g. `P/M04514.lean`
23:     - `w439130.w611278.w219925` — variants 8, instances 22, projects 4, e.g. `P/M05176.lean`
24:     - `w439130.w611278.w466598` — variants 8, instances 24, projects 4, e.g. `P/M02675.lean`
25:     - `w439130.w611278.Cone` — variants 6, instances 18, projects 4, e.g. `P/M37192.lean`
26:     - `w439130.w611278.v651840` — variants 6, instances 6, projects 1, e.g. `P/M17448.lean`
27:     - `w439130.w611278.w651927` — variants 5, instances 16, projects 4, e.g. `P/M08976.lean`
28:     - `w439130.w611278.v897773` — variants 4, instances 8, projects 2, e.g. `P/M19233.lean`
29:     - `w439130.w611278.w831822` — variants 4, instances 8, projects 2, e.g. `P/M06475.lean`
30:     - `w439130.w611278.w949397` — variants 4, instances 10, projects 3, e.g. `P/M33785.lean`
31:     - `w439130.w611278.w115111` — variants 3, instances 9, projects 3, e.g. `P/M39558.lean`
32:     - `w439130.w611278.w150362` — variants 2, instances 5, projects 3, e.g. `P/M33533.lean`
33:     - `w439130.w611278.w193412` — variants 2, instances 4, projects 2, e.g. `P/M48765.lean`
34:     - `w439130.w611278.w261005` — variants 2, instances 6, projects 3, e.g. `P/M21468.lean`
35:     - `w439130.w611278.w264068` — variants 2, instances 4, projects 2, e.g. `P/M13097.lean`
36:     - `w439130.w611278.w310290` — variants 2, instances 4, projects 2, e.g. `P/M03602.lean`
37:     - `w439130.w611278.w374183` — variants 2, instances 4, projects 2, e.g. `P/M03602.lean`
38:     - `w439130.w611278.w462866` — variants 2, instances 4, projects 2, e.g. `P/M10884.lean`
39:     - `w439130.w611278.w866350` — variants 2, instances 4, projects 2, e.g. `P/M53489.lean`
40:     - `w439130.w611278.w974276` — variants 2, instances 6, projects 3, e.g. `P/M15839.lean`
41:     - `w439130.w611278.w044864` — variants 1, instances 3, projects 3, e.g. `P/M99757.lean`
42:     - `w439130.w611278.w121505` — variants 1, instances 2, projects 2, e.g. `P/M90671.lean`
43:     - `w439130.w611278.w171150` — variants 1, instances 2, projects 2, e.g. `P/M01858.lean`
44:     - `w439130.w611278.w254082` — variants 1, instances 2, projects 2, e.g. `P/M12768.lean`
45:     - `w439130.w611278.w298518` — variants 1, instances 3, projects 3, e.g. `P/M89665.lean`
46:     - `w439130.w611278.w302337` — variants 1, instances 2, projects 2, e.g. `P/M28085.lean`
47:     - `w439130.w611278.w304846` — variants 1, instances 2, projects 2, e.g. `P/M32284.lean`
48:     - `w439130.w611278.w314809` — variants 1, instances 2, projects 2, e.g. `P/M23442.lean`
49:     - `w439130.w611278.w344511` — variants 1, instances 2, projects 2, e.g. `P/M74322.lean`
50:     - `w439130.w611278.w348975` — variants 1, instances 2, projects 2, e.g. `P/M93171.lean`
51:     - `w439130.w611278.w361020` — variants 1, instances 2, projects 2, e.g. `P/M81393.lean`
52:     - `w439130.w611278.w401295` — variants 1, instances 2, projects 2, e.g. `P/M90869.lean`
53:     - `w439130.w611278.w429382` — variants 1, instances 3, projects 3, e.g. `P/M59562.lean`
54:     - `w439130.w611278.w429977` — variants 1, instances 3, projects 3, e.g. `P/M99128.lean`
55:     - `w439130.w611278.w459051` — variants 1, instances 2, projects 2, e.g. `P/M44298.lean`
56:     - `w439130.w611278.w557926` — variants 1, instances 2, projects 2, e.g. `P/M57606.lean`
57:     - `w439130.w611278.w558219` — variants 1, instances 4, projects 4, e.g. `P/M25304.lean`
58:     - `w439130.w611278.w564651` — variants 1, instances 2, projects 2, e.g. `P/M45952.lean`
59:     - `w439130.w611278.w661293` — variants 1, instances 2, projects 2, e.g. `P/M59580.lean`
60:     - `w439130.w611278.w681647` — variants 1, instances 2, projects 2, e.g. `P/M09948.lean`
61:     - `w439130.w611278.w764299` — variants 1, instances 2, projects 2, e.g. `P/M97729.lean`
62:     - `w439130.w611278.w767757` — variants 1, instances 3, projects 3, e.g. `P/M71763.lean`
63:     - `w439130.w611278.w839920` — variants 1, instances 2, projects 2, e.g. `P/M43900.lean`
64:     - `w439130.w611278.w868571` — variants 1, instances 2, projects 2, e.g. `P/M76903.lean`
65:     - `w439130.w611278.w896987` — variants 1, instances 2, projects 2, e.g. `P/M44464.lean`
66:     - `w439130.w611278.w950109` — variants 1, instances 2, projects 2, e.g. `P/M71067.lean`
67:     - `w439130.w611278.w969611` — variants 1, instances 4, projects 4, e.g. `P/M16399.lean`
68:     - `w439130.w611278.w973273` — variants 1, instances 2, projects 2, e.g. `P/M15478.lean`
69:     - `w439130.w611278.w977985` — variants 1, instances 3, projects 3, e.g. `P/M58529.lean`
70:     - `w439130.w611278.w999295` — variants 1, instances 2, projects 2, e.g. `P/M46863.lean`
71:   - `w439130.w705092` — variants 1393, instances 2018, projects 4, e.g. `P/M00017.lean`
72:     - `w439130.w705092.w541206` — variants 162, instances 180, projects 4, e.g. `P/M00017.lean`
73:     - `w439130.w705092.w494574` — variants 138, instances 138, projects 1, e.g. `P/M00055.lean`
74:     - `w439130.w705092.v776857` — variants 113, instances 226, projects 2, e.g. `P/M01874.lean`
75:     - `w439130.w705092.Cone` — variants 96, instances 189, projects 2, e.g. `P/M01837.lean`
76:     - `w439130.w705092.w742786` — variants 93, instances 94, projects 2, e.g. `P/M00047.lean`
77:     - `w439130.w705092.w151119` — variants 91, instances 91, projects 1, e.g. `P/M00678.lean`
78:     - `w439130.w705092.v746865` — variants 66, instances 134, projects 4, e.g. `P/M03464.lean`
79:     - `w439130.w705092.Field` — variants 63, instances 101, projects 3, e.g. `P/M00832.lean`
80:     - `w439130.w705092.w113691` — variants 62, instances 62, projects 1, e.g. `P/M01162.lean`
81:     - `w439130.w705092.w823593` — variants 60, instances 60, projects 1, e.g. `P/M03039.lean`
82:     - `w439130.w705092.Order` — variants 58, instances 116, projects 2, e.g. `P/M04902.lean`
83:     - `w439130.w705092.w374723` — variants 53, instances 84, projects 2, e.g. `P/M01531.lean`
84:     - `w439130.w705092.w303889` — variants 48, instances 48, projects 1, e.g. `P/M00370.lean`
85:     - `w439130.w705092.v262492` — variants 46, instances 92, projects 2, e.g. `P/M00878.lean`
86:     - `w439130.w705092.v651840` — variants 43, instances 86, projects 2, e.g. `P/M01076.lean`
87:     - `w439130.w705092.Core` — variants 37, instances 74, projects 2, e.g. `P/M01636.lean`
88:     - `w439130.w705092.v256363` — variants 30, instances 30, projects 1, e.g. `P/M01535.lean`
89:     - `w439130.w705092.v028199` — variants 22, instances 44, projects 2, e.g. `P/M14720.lean`
90:     - `w439130.w705092.w057328` — variants 22, instances 44, projects 2, e.g. `P/M00440.lean`
91:     - `w439130.w705092.w738162` — variants 22, instances 24, projects 3, e.g. `P/M02827.lean`
92:     - `w439130.w705092.w564828` — variants 20, instances 20, projects 1, e.g. `P/M03558.lean`
93:     - `w439130.w705092.w897473` — variants 9, instances 18, projects 2, e.g. `P/M27199.lean`
94:     - `w439130.w705092.v298554` — variants 1, instances 2, projects 2, e.g. `P/M49245.lean`
95:     - `w439130.w705092.w166840` — variants 1, instances 2, projects 2, e.g. `P/M40759.lean`
96:     - `w439130.w705092.w209440` — variants 1, instances 2, projects 2, e.g. `P/M81945.lean`
97:   - `w439130.w906888` — variants 1299, instances 3695, projects 5, e.g. `P/M00037.lean`
98:     - `w439130.w906888.w682013` — variants 273, instances 698, projects 5, e.g. `P/M00260.lean`
99:     - `w439130.w906888.w565755` — variants 185, instances 602, projects 5, e.g. `P/M00731.lean`
100:     - `w439130.w906888.v602443` — variants 184, instances 526, projects 5, e.g. `P/M00037.lean`
101:     - `w439130.w906888.w735106` — variants 68, instances 189, projects 5, e.g. `P/M01500.lean`
102:     - `w439130.w906888.w042895` — variants 64, instances 174, projects 5, e.g. `P/M02871.lean`
103:     - `w439130.w906888.w487073` — variants 55, instances 99, projects 4, e.g. `P/M00247.lean`
104:     - `w439130.w906888.w731238` — variants 53, instances 265, projects 5, e.g. `P/M00639.lean`
105:     - `w439130.w906888.v285448` — variants 32, instances 108, projects 5, e.g. `P/M00535.lean`
106:     - `w439130.w906888.v033979` — variants 15, instances 38, projects 5, e.g. `P/M11723.lean`
107:     - `w439130.w906888.w750358` — variants 14, instances 35, projects 5, e.g. `P/M03700.lean`
108:     - `w439130.w906888.v992012` — variants 6, instances 9, projects 3, e.g. `P/M15878.lean`
109:     - `w439130.w906888.w493996` — variants 6, instances 18, projects 5, e.g. `P/M08717.lean`
110:     - `w439130.w906888.w585747` — variants 6, instances 15, projects 5, e.g. `P/M01419.lean`
111:     - `w439130.w906888.w145946` — variants 5, instances 14, projects 5, e.g. `P/M00756.lean`
112:     - `w439130.w906888.w377954` — variants 5, instances 17, projects 5, e.g. `P/M09692.lean`
113:     - `w439130.w906888.w434035` — variants 4, instances 10, projects 5, e.g. `P/M10169.lean`
114:     - `w439130.w906888.w558936` — variants 4, instances 10, projects 5, e.g. `P/M00347.lean`
115:     - `w439130.w906888.w073616` — variants 3, instances 9, projects 5, e.g. `P/M08717.lean`
116:     - `w439130.w906888.w080456` — variants 3, instances 5, projects 5, e.g. `P/M38549.lean`
117:     - `w439130.w906888.w117566` — variants 2, instances 5, projects 5, e.g. `P/M55182.lean`
118:     - `w439130.w906888.w150210` — variants 2, instances 5, projects 5, e.g. `P/M48466.lean`
119:     - `w439130.w906888.w171691` — variants 2, instances 5, projects 5, e.g. `P/M51419.lean`
120:     - `w439130.w906888.w225357` — variants 2, instances 5, projects 5, e.g. `P/M18427.lean`
121:     - `w439130.w906888.w248249` — variants 2, instances 5, projects 5, e.g. `P/M14851.lean`
122:     - `w439130.w906888.w434613` — variants 2, instances 5, projects 5, e.g. `P/M07511.lean`
123:     - `w439130.w906888.w464698` — variants 2, instances 5, projects 5, e.g. `P/M33169.lean`
124:     - `w439130.w906888.w521680` — variants 2, instances 5, projects 5, e.g. `P/M33362.lean`
125:     - `w439130.w906888.w589178` — variants 2, instances 4, projects 4, e.g. `P/M41267.lean`
126:     - `w439130.w906888.w649806` — variants 2, instances 5, projects 5, e.g. `P/M34306.lean`
127:     - `w439130.w906888.w827852` — variants 2, instances 5, projects 5, e.g. `P/M46165.lean`
128:     - `w439130.w906888.w835620` — variants 2, instances 5, projects 5, e.g. `P/M17923.lean`
129:     - `w439130.w906888.w839457` — variants 2, instances 5, projects 5, e.g. `P/M02612.lean`
130:     - `w439130.w906888.w859223` — variants 2, instances 5, projects 5, e.g. `P/M26949.lean`
131:     - `w439130.w906888.w884832` — variants 2, instances 5, projects 5, e.g. `P/M75604.lean`
132:     - `w439130.w906888.w945279` — variants 2, instances 5, projects 5, e.g. `P/M80147.lean`
133:     - `w439130.w906888.w959244` — variants 2, instances 4, projects 4, e.g. `P/M25511.lean`
134:     - `w439130.w906888.w095010` — variants 1, instances 5, projects 5, e.g. `P/M82408.lean`
135:     - `w439130.w906888.w332718` — variants 1, instances 1, projects 1, e.g. `P/M98331.lean`
136:     - `w439130.w906888.w421389` — variants 1, instances 5, projects 5, e.g. `P/M02549.lean`
137:     - `w439130.w906888.w699321` — variants 1, instances 1, projects 1, e.g. `P/M07280.lean`
138:   - `w439130.V` — variants 1157, instances 5946, projects 14, e.g. `P/M00111.lean`
139:     - `w439130.V.w618655` — variants 265, instances 1403, projects 14, e.g. `P/M00854.lean`
140:     - `w439130.V.w121505` — variants 201, instances 793, projects 4, e.g. `P/M00670.lean`
141:     - `w439130.V.v817492` — variants 170, instances 582, projects 6, e.g. `P/M00759.lean`
142:     - `w439130.V.w052580` — variants 122, instances 358, projects 7, e.g. `P/M03902.lean`
143:     - `w439130.V.w214750` — variants 94, instances 566, projects 14, e.g. `P/M00646.lean`
144:     - `w439130.V.w564828` — variants 72, instances 416, projects 13, e.g. `P/M00295.lean`
145:     - `w439130.V.v801307` — variants 37, instances 273, projects 14, e.g. `P/M04500.lean`
146:     - `w439130.V.w874488` — variants 23, instances 169, projects 13, e.g. `P/M02031.lean`
147:     - `w439130.V.v748001` — variants 20, instances 173, projects 13, e.g. `P/M00111.lean`
148:     - `w439130.V.v756704` — variants 20, instances 195, projects 13, e.g. `P/M08982.lean`
149:     - `w439130.V.v878938` — variants 19, instances 168, projects 13, e.g. `P/M00680.lean`
150:     - `w439130.V.v992012` — variants 18, instances 103, projects 13, e.g. `P/M01699.lean`
151:     - `w439130.V.v621234` — variants 17, instances 125, projects 13, e.g. `P/M02223.lean`
152:     - `w439130.V.v665907` — variants 15, instances 102, projects 13, e.g. `P/M01730.lean`
153:     - `w439130.V.w850248` — variants 15, instances 169, projects 13, e.g. `P/M03476.lean`
154:     - `w439130.V.w972680` — variants 15, instances 124, projects 13, e.g. `P/M01304.lean`
155:     - `w439130.V.v651840` — variants 13, instances 98, projects 12, e.g. `P/M04438.lean`
156:     - `w439130.V.w159965` — variants 9, instances 82, projects 10, e.g. `P/M02736.lean`
157:     - `w439130.V.w704960` — variants 3, instances 3, projects 1, e.g. `P/M83433.lean`
158:     - `w439130.V.w402570` — variants 2, instances 9, projects 7, e.g. `P/M00584.lean`
159:     - `w439130.V.v285448` — variants 1, instances 5, projects 5, e.g. `P/M88628.lean`
160:     - `w439130.V.v294081` — variants 1, instances 2, projects 2, e.g. `P/M43385.lean`
161:     - `w439130.V.v502029` — variants 1, instances 1, projects 1, e.g. `P/M65406.lean`
162:   - `w439130.w893729` — variants 771, instances 771, projects 1, e.g. `P/M00143.lean`
163:     - `w439130.w893729.v024315` — variants 101, instances 101, projects 1, e.g. `P/M00355.lean`
164:     - `w439130.w893729.w052580` — variants 86, instances 86, projects 1, e.g. `P/M03190.lean`
165:     - `w439130.w893729.v010040` — variants 77, instances 77, projects 1, e.g. `P/M00154.lean`
166:     - `w439130.w893729.w657597` — variants 71, instances 71, projects 1, e.g. `P/M00709.lean`
167:     - `w439130.w893729.v999155` — variants 55, instances 55, projects 1, e.g. `P/M00143.lean`
168:     - `w439130.w893729.Loc` — variants 53, instances 53, projects 1, e.g. `P/M05237.lean`
169:     - `w439130.w893729.w303889` — variants 40, instances 40, projects 1, e.g. `P/M00953.lean`
170:     - `w439130.w893729.Scheme` — variants 39, instances 39, projects 1, e.g. `P/M03163.lean`
171:     - `w439130.w893729.Val` — variants 37, instances 37, projects 1, e.g. `P/M05872.lean`
172:     - `w439130.w893729.v084879` — variants 30, instances 30, projects 1, e.g. `P/M00235.lean`
173:     - `w439130.w893729.Inter` — variants 27, instances 27, projects 1, e.g. `P/M05098.lean`
174:     - `w439130.w893729.v425721` — variants 27, instances 27, projects 1, e.g. `P/M01381.lean`
175:     - `w439130.w893729.w135607` — variants 26, instances 26, projects 1, e.g. `P/M01546.lean`
176:     - `w439130.w893729.v234420` — variants 21, instances 21, projects 1, e.g. `P/M04680.lean`
177:     - `w439130.w893729.v240138` — variants 15, instances 15, projects 1, e.g. `P/M14392.lean`
178:     - `w439130.w893729.v287062` — variants 11, instances 11, projects 1, e.g. `P/M02207.lean`
179:     - `w439130.w893729.v037641` — variants 10, instances 10, projects 1, e.g. `P/M04461.lean`
180:     - `w439130.w893729.w122520` — variants 5, instances 5, projects 1, e.g. `P/M10293.lean`
181:     - `w439130.w893729.w133511` — variants 3, instances 3, projects 1, e.g. `P/M25446.lean`
182:     - `w439130.w893729.w771794` — variants 3, instances 3, projects 1, e.g. `P/M19868.lean`
183:     - `w439130.w893729.w839332` — variants 2, instances 2, projects 1, e.g. `P/M03287.lean`
184:     - `w439130.w893729.v190655` — variants 1, instances 1, projects 1, e.g. `P/M99564.lean`
185:     - `w439130.w893729.w508219` — variants 1, instances 1, projects 1, e.g. `P/M56789.lean`
186:     - `w439130.w893729.w722995` — variants 1, instances 1, projects 1, e.g. `P/M98866.lean`
187:   - `w439130.w902588` — variants 653, instances 653, projects 1, e.g. `P/M00116.lean`
188:     - `w439130.w902588.w984841` — variants 88, instances 88, projects 1, e.g. `P/M00380.lean`
189:     - `w439130.w902588.v878938` — variants 59, instances 59, projects 1, e.g. `P/M03840.lean`
190:     - `w439130.w902588.w526801` — variants 59, instances 59, projects 1, e.g. `P/M02164.lean`
191:     - `w439130.w902588.v581810` — variants 58, instances 58, projects 1, e.g. `P/M01143.lean`
192:     - `w439130.w902588.w647378` — variants 57, instances 57, projects 1, e.g. `P/M00971.lean`
193:     - `w439130.w902588.Pair` — variants 48, instances 48, projects 1, e.g. `P/M01260.lean`
194:     - `w439130.w902588.w281130` — variants 40, instances 40, projects 1, e.g. `P/M01557.lean`
195:     - `w439130.w902588.v349236` — variants 25, instances 25, projects 1, e.g. `P/M02989.lean`
196:     - `w439130.w902588.w880667` — variants 24, instances 24, projects 1, e.g. `P/M06138.lean`
197:     - `w439130.w902588.Height` — variants 21, instances 21, projects 1, e.g. `P/M00653.lean`
198:     - `w439130.w902588.v819083` — variants 17, instances 17, projects 1, e.g. `P/M06091.lean`
199:     - `w439130.w902588.v262029` — variants 8, instances 8, projects 1, e.g. `P/M00116.lean`
200:     - `w439130.w902588.w048781` — variants 5, instances 5, projects 1, e.g. `P/M03830.lean`
201:     - `w439130.w902588.w289150` — variants 5, instances 5, projects 1, e.g. `P/M14928.lean`
202:     - `w439130.w902588.w753444` — variants 4, instances 4, projects 1, e.g. `P/M14928.lean`
203:     - `w439130.w902588.w189345` — variants 3, instances 3, projects 1, e.g. `P/M01909.lean`
204:     - `w439130.w902588.w877358` — variants 3, instances 3, projects 1, e.g. `P/M50120.lean`
205:     - `w439130.w902588.w379812` — variants 2, instances 2, projects 1, e.g. `P/M53770.lean`
206:     - `w439130.w902588.w398337` — variants 2, instances 2, projects 1, e.g. `P/M49711.lean`
207:     - `w439130.w902588.w738769` — variants 2, instances 2, projects 1, e.g. `P/M15710.lean`
208:     - `w439130.w902588.Frame` — variants 1, instances 1, projects 1, e.g. `P/M93737.lean`
209:     - `w439130.w902588.v211053` — variants 1, instances 1, projects 1, e.g. `P/M93737.lean`
210:     - `w439130.w902588.v861911` — variants 1, instances 1, projects 1, e.g. `P/M21913.lean`
211:     - `w439130.w902588.w010232` — variants 1, instances 1, projects 1, e.g. `P/M11808.lean`
212:     - `w439130.w902588.w040375` — variants 1, instances 1, projects 1, e.g. `P/M53730.lean`
213:     - `w439130.w902588.w051000` — variants 1, instances 1, projects 1, e.g. `P/M85949.lean`
214:     - `w439130.w902588.w079773` — variants 1, instances 1, projects 1, e.g. `P/M40420.lean`
215:     - `w439130.w902588.w141245` — variants 1, instances 1, projects 1, e.g. `P/M86581.lean`
216:     - `w439130.w902588.w153748` — variants 1, instances 1, projects 1, e.g. `P/M61317.lean`
217:     - `w439130.w902588.w172191` — variants 1, instances 1, projects 1, e.g. `P/M20177.lean`
218:     - `w439130.w902588.w173521` — variants 1, instances 1, projects 1, e.g. `P/M64579.lean`
219:     - `w439130.w902588.w175226` — variants 1, instances 1, projects 1, e.g. `P/M23760.lean`
220:     - `w439130.w902588.w200949` — variants 1, instances 1, projects 1, e.g. `P/M88163.lean`
221:     - `w439130.w902588.w231360` — variants 1, instances 1, projects 1, e.g. `P/M65751.lean`
222:     - `w439130.w902588.w233393` — variants 1, instances 1, projects 1, e.g. `P/M48197.lean`
223:     - `w439130.w902588.w306566` — variants 1, instances 1, projects 1, e.g. `P/M00963.lean`
224:     - `w439130.w902588.w347804` — variants 1, instances 1, projects 1, e.g. `P/M25176.lean`
225:     - `w439130.w902588.w357421` — variants 1, instances 1, projects 1, e.g. `P/M91110.lean`
226:     - `w439130.w902588.w364449` — variants 1, instances 1, projects 1, e.g. `P/M16625.lean`
227:     - `w439130.w902588.w367017` — variants 1, instances 1, projects 1, e.g. `P/M60305.lean`
228:     - `w439130.w902588.w368819` — variants 1, instances 1, projects 1, e.g. `P/M74558.lean`
229:     - `w439130.w902588.w384176` — variants 1, instances 1, projects 1, e.g. `P/M74752.lean`
230:     - `w439130.w902588.w412794` — variants 1, instances 1, projects 1, e.g. `P/M27770.lean`
231:     - `w439130.w902588.w431502` — variants 1, instances 1, projects 1, e.g. `P/M01008.lean`
232:     - `w439130.w902588.w472007` — variants 1, instances 1, projects 1, e.g. `P/M84423.lean`
233:     - `w439130.w902588.w472691` — variants 1, instances 1, projects 1, e.g. `P/M73760.lean`
234:     - `w439130.w902588.w474001` — variants 1, instances 1, projects 1, e.g. `P/M50967.lean`
235:     - `w439130.w902588.w478696` — variants 1, instances 1, projects 1, e.g. `P/M33091.lean`
236:     - `w439130.w902588.w485864` — variants 1, instances 1, projects 1, e.g. `P/M15452.lean`
237:     - `w439130.w902588.w503877` — variants 1, instances 1, projects 1, e.g. `P/M82502.lean`
238:     - `w439130.w902588.w535816` — variants 1, instances 1, projects 1, e.g. `P/M66505.lean`
239:     - `w439130.w902588.w549286` — variants 1, instances 1, projects 1, e.g. `P/M85140.lean`
240:     - `w439130.w902588.w569157` — variants 1, instances 1, projects 1, e.g. `P/M47157.lean`
241:     - `w439130.w902588.w598455` — variants 1, instances 1, projects 1, e.g. `P/M84444.lean`
242:     - `w439130.w902588.w606029` — variants 1, instances 1, projects 1, e.g. `P/M30106.lean`
243:     - `w439130.w902588.w632648` — variants 1, instances 1, projects 1, e.g. `P/M06284.lean`
244:     - `w439130.w902588.w637084` — variants 1, instances 1, projects 1, e.g. `P/M61799.lean`
245:     - `w439130.w902588.w689258` — variants 1, instances 1, projects 1, e.g. `P/M68014.lean`
246:     - `w439130.w902588.w699971` — variants 1, instances 1, projects 1, e.g. `P/M59268.lean`
247:     - `w439130.w902588.w705606` — variants 1, instances 1, projects 1, e.g. `P/M25560.lean`
248:     - `w439130.w902588.w715355` — variants 1, instances 1, projects 1, e.g. `P/M04837.lean`
249:     - `w439130.w902588.w729660` — variants 1, instances 1, projects 1, e.g. `P/M13301.lean`
250:     - `w439130.w902588.w750974` — variants 1, instances 1, projects 1, e.g. `P/M60652.lean`
251:     - `w439130.w902588.w813469` — variants 1, instances 1, projects 1, e.g. `P/M40858.lean`
252:     - `w439130.w902588.w815563` — variants 1, instances 1, projects 1, e.g. `P/M88429.lean`
253:     - `w439130.w902588.w888714` — variants 1, instances 1, projects 1, e.g. `P/M13839.lean`
254:     - `w439130.w902588.w900686` — variants 1, instances 1, projects 1, e.g. `P/M17366.lean`
255:     - `w439130.w902588.w920342` — variants 1, instances 1, projects 1, e.g. `P/M68601.lean`
256:     - `w439130.w902588.w929081` — variants 1, instances 1, projects 1, e.g. `P/M55221.lean`
257:     - `w439130.w902588.w934146` — variants 1, instances 1, projects 1, e.g. `P/M60769.lean`
258:     - `w439130.w902588.w968521` — variants 1, instances 1, projects 1, e.g. `P/M51602.lean`
259:     - `w439130.w902588.w991311` — variants 1, instances 1, projects 1, e.g. `P/M84943.lean`
260:   - `w439130.E` — variants 554, instances 4333, projects 14, e.g. `P/M00386.lean`
261:     - `w439130.E.w999802` — variants 96, instances 547, projects 12, e.g. `P/M01936.lean`
262:     - `w439130.E.w816080` — variants 76, instances 842, projects 13, e.g. `P/M03238.lean`
263:     - `w439130.E.v208099` — variants 38, instances 299, projects 13, e.g. `P/M00386.lean`
264:     - `w439130.E.w969710` — variants 37, instances 228, projects 12, e.g. `P/M19989.lean`
265:     - `w439130.E.w735106` — variants 36, instances 366, projects 13, e.g. `P/M03555.lean`
266:     - `w439130.E.v307400` — variants 31, instances 208, projects 13, e.g. `P/M08191.lean`
267:     - `w439130.E.w541061` — variants 30, instances 296, projects 14, e.g. `P/M08147.lean`
268:     - `w439130.E.v902892` — variants 29, instances 208, projects 13, e.g. `P/M01980.lean`
269:     - `w439130.E.v798222` — variants 24, instances 190, projects 14, e.g. `P/M00499.lean`
270:     - `w439130.E.w175802` — variants 23, instances 156, projects 13, e.g. `P/M03897.lean`
271:     - `w439130.E.w790156` — variants 23, instances 95, projects 12, e.g. `P/M15264.lean`
272:     - `w439130.E.v234420` — variants 21, instances 143, projects 13, e.g. `P/M03444.lean`
273:     - `w439130.E.v973332` — variants 21, instances 143, projects 13, e.g. `P/M05779.lean`
274:     - `w439130.E.w178017` — variants 20, instances 175, projects 13, e.g. `P/M00409.lean`
275:     - `w439130.E.w497490` — variants 13, instances 169, projects 13, e.g. `P/M09089.lean`
276:     - `w439130.E.v692232` — variants 12, instances 100, projects 14, e.g. `P/M03416.lean`
277:     - `w439130.E.w785088` — variants 4, instances 26, projects 13, e.g. `P/M41443.lean`
278:     - `w439130.E.w980052` — variants 4, instances 15, projects 14, e.g. `P/M26213.lean`
279:     - `w439130.E.w143928` — variants 2, instances 13, projects 13, e.g. `P/M46731.lean`
280:   - `w439130.v447140` — variants 487, instances 680, projects 9, e.g. `P/M00016.lean`
281:     - `w439130.v447140.v804606` — variants 303, instances 488, projects 9, e.g. `P/M00016.lean`
282:     - `w439130.v447140.v204334` — variants 40, instances 40, projects 1, e.g. `P/M05302.lean`
283:     - `w439130.v447140.w851393` — variants 39, instances 39, projects 1, e.g. `P/M05638.lean`
284:     - `w439130.v447140.w634088` — variants 2, instances 2, projects 1, e.g. `P/M29490.lean`
285:     - `w439130.v447140.Liouville` — variants 1, instances 1, projects 1, e.g. `P/M94467.lean`
286:     - `w439130.v447140.w000119` — variants 1, instances 1, projects 1, e.g. `P/M28021.lean`
287:     - `w439130.v447140.w380431` — variants 1, instances 1, projects 1, e.g. `P/M17470.lean`
288:     - `w439130.v447140.w665081` — variants 1, instances 1, projects 1, e.g. `P/M28895.lean`
289:   - `w439130.v262029` — variants 463, instances 1695, projects 14, e.g. `P/M00411.lean`
290:     - `w439130.v262029.w988133` — variants 137, instances 576, projects 6, e.g. `P/M00411.lean`
291:     - `w439130.v262029.w374723` — variants 112, instances 545, projects 12, e.g. `P/M01236.lean`
292:     - `w439130.v262029.v131027` — variants 101, instances 177, projects 4, e.g. `P/M01414.lean`
293:     - `w439130.v262029.v819083` — variants 36, instances 108, projects 3, e.g. `P/M02446.lean`
294:     - `w439130.v262029.w487073` — variants 32, instances 178, projects 11, e.g. `P/M11072.lean`
295:     - `w439130.v262029.w451509` — variants 24, instances 59, projects 7, e.g. `P/M10387.lean`
296:     - `w439130.v262029.w945044` — variants 15, instances 31, projects 4, e.g. `P/M06156.lean`
297:     - `w439130.v262029.w761258` — variants 5, instances 11, projects 4, e.g. `P/M10578.lean`
298:     - `w439130.v262029.v113175` — variants 1, instances 10, projects 10, e.g. `P/M61177.lean`
299:   - `w439130.w250134` — variants 461, instances 931, projects 3, e.g. `P/M00009.lean`
300:     - `w439130.w250134.w618655` — variants 42, instances 93, projects 3, e.g. `P/M00923.lean`
301:     - `w439130.w250134.v370472` — variants 27, instances 54, projects 2, e.g. `P/M01166.lean`
302:     - `w439130.w250134.v760493` — variants 26, instances 52, projects 2, e.g. `P/M17597.lean`
303:     - `w439130.w250134.w453766` — variants 26, instances 52, projects 2, e.g. `P/M13433.lean`
304:     - `w439130.w250134.w433795` — variants 23, instances 46, projects 2, e.g. `P/M00559.lean`
305:     - `w439130.w250134.v088177` — variants 16, instances 32, projects 2, e.g. `P/M03898.lean`
306:     - `w439130.w250134.Frame` — variants 14, instances 28, projects 2, e.g. `P/M00451.lean`
307:     - `w439130.w250134.w194980` — variants 10, instances 20, projects 2, e.g. `P/M22658.lean`
308:     - `w439130.w250134.v100803` — variants 6, instances 12, projects 2, e.g. `P/M07011.lean`
309:     - `w439130.w250134.w979426` — variants 6, instances 12, projects 2, e.g. `P/M09846.lean`
310:     - `w439130.w250134.w201712` — variants 5, instances 10, projects 2, e.g. `P/M28838.lean`
311:     - `w439130.w250134.w794575` — variants 5, instances 10, projects 2, e.g. `P/M06728.lean`
312:     - `w439130.w250134.w936449` — variants 5, instances 10, projects 2, e.g. `P/M22638.lean`
313:     - `w439130.w250134.w314732` — variants 4, instances 8, projects 2, e.g. `P/M22658.lean`
314:     - `w439130.w250134.w609803` — variants 4, instances 8, projects 2, e.g. `P/M16532.lean`
315:     - `w439130.w250134.w179269` — variants 3, instances 6, projects 2, e.g. `P/M05987.lean`
316:     - `w439130.w250134.w189896` — variants 3, instances 6, projects 2, e.g. `P/M31400.lean`
317:     - `w439130.w250134.w274735` — variants 3, instances 6, projects 2, e.g. `P/M29027.lean`
318:     - `w439130.w250134.w574486` — variants 3, instances 6, projects 2, e.g. `P/M42218.lean`
319:     - `w439130.w250134.w925180` — variants 3, instances 6, projects 2, e.g. `P/M02317.lean`
320:     - `w439130.w250134.w001041` — variants 2, instances 4, projects 2, e.g. `P/M06574.lean`
321:     - `w439130.w250134.w038900` — variants 2, instances 4, projects 2, e.g. `P/M72609.lean`
322:     - `w439130.w250134.w119141` — variants 2, instances 4, projects 2, e.g. `P/M24525.lean`
323:     - `w439130.w250134.w577912` — variants 2, instances 4, projects 2, e.g. `P/M66300.lean`
324:     - `w439130.w250134.w698571` — variants 2, instances 4, projects 2, e.g. `P/M00066.lean`
325:     - `w439130.w250134.w950109` — variants 2, instances 4, projects 2, e.g. `P/M49545.lean`
326:     - `w439130.w250134.v140110` — variants 1, instances 2, projects 2, e.g. `P/M24046.lean`
327:     - `w439130.w250134.v556251` — variants 1, instances 2, projects 2, e.g. `P/M60519.lean`
328:     - `w439130.w250134.w014759` — variants 1, instances 2, projects 2, e.g. `P/M75674.lean`
329:     - `w439130.w250134.w084521` — variants 1, instances 2, projects 2, e.g. `P/M67757.lean`
330:     - `w439130.w250134.w130153` — variants 1, instances 2, projects 2, e.g. `P/M32450.lean`
331:     - `w439130.w250134.w265536` — variants 1, instances 2, projects 2, e.g. `P/M33268.lean`
332:     - `w439130.w250134.w390194` — variants 1, instances 2, projects 2, e.g. `P/M32450.lean`
333:     - `w439130.w250134.w405588` — variants 1, instances 2, projects 2, e.g. `P/M00009.lean`
334:     - `w439130.w250134.w559672` — variants 1, instances 2, projects 2, e.g. `P/M39248.lean`
335:     - `w439130.w250134.w700619` — variants 1, instances 2, projects 2, e.g. `P/M05217.lean`
336:     - `w439130.w250134.w785510` — variants 1, instances 2, projects 2, e.g. `P/M39248.lean`
337:     - `w439130.w250134.w789119` — variants 1, instances 2, projects 2, e.g. `P/M06728.lean`
338:     - `w439130.w250134.w818322` — variants 1, instances 2, projects 2, e.g. `P/M60519.lean`
339:     - `w439130.w250134.w901597` — variants 1, instances 2, projects 2, e.g. `P/M09498.lean`
340:     - `w439130.w250134.w943866` — variants 1, instances 2, projects 2, e.g. `P/M19231.lean`
341:   - `w439130.w772194` — variants 458, instances 1222, projects 4, e.g. `P/M00215.lean`
342:     - `w439130.w772194.v795747` — variants 107, instances 211, projects 3, e.g. `P/M00970.lean`
343:     - `w439130.w772194.w438592` — variants 59, instances 172, projects 4, e.g. `P/M00542.lean`
344:     - `w439130.w772194.w631018` — variants 13, instances 48, projects 4, e.g. `P/M01392.lean`
345:     - `w439130.w772194.w739462` — variants 10, instances 20, projects 4, e.g. `P/M34125.lean`
346:     - `w439130.w772194.w187975` — variants 7, instances 21, projects 3, e.g. `P/M13091.lean`
347:     - `w439130.w772194.w367944` — variants 6, instances 18, projects 3, e.g. `P/M06524.lean`
348:     - `w439130.w772194.w554757` — variants 6, instances 24, projects 4, e.g. `P/M11888.lean`
349:     - `w439130.w772194.w285322` — variants 5, instances 12, projects 3, e.g. `P/M02172.lean`
350:     - `w439130.w772194.w821935` — variants 5, instances 20, projects 4, e.g. `P/M04752.lean`
351:     - `w439130.w772194.w967689` — variants 5, instances 15, projects 3, e.g. `P/M24838.lean`
352:     - `w439130.w772194.v782823` — variants 3, instances 9, projects 3, e.g. `P/M41558.lean`
353:     - `w439130.w772194.w015177` — variants 3, instances 9, projects 3, e.g. `P/M21483.lean`
354:     - `w439130.w772194.w084838` — variants 3, instances 9, projects 3, e.g. `P/M49901.lean`
355:     - `w439130.w772194.w098202` — variants 3, instances 12, projects 4, e.g. `P/M10805.lean`
356:     - `w439130.w772194.w008102` — variants 2, instances 4, projects 4, e.g. `P/M16563.lean`
357:     - `w439130.w772194.w159512` — variants 2, instances 4, projects 4, e.g. `P/M93916.lean`
358:     - `w439130.w772194.w167985` — variants 2, instances 4, projects 4, e.g. `P/M82663.lean`
359:     - `w439130.w772194.w451169` — variants 2, instances 3, projects 3, e.g. `P/M70168.lean`
360:     - `w439130.w772194.w504107` — variants 2, instances 4, projects 4, e.g. `P/M59145.lean`
361:     - `w439130.w772194.w550005` — variants 2, instances 6, projects 3, e.g. `P/M18897.lean`
362:     - `w439130.w772194.w752200` — variants 2, instances 3, projects 3, e.g. `P/M21324.lean`
363:     - `w439130.w772194.Cone` — variants 1, instances 4, projects 4, e.g. `P/M29184.lean`
364:     - `w439130.w772194.v290240` — variants 1, instances 3, projects 3, e.g. `P/M29645.lean`
365:     - `w439130.w772194.v385816` — variants 1, instances 3, projects 3, e.g. `P/M63188.lean`
366:     - `w439130.w772194.v748001` — variants 1, instances 4, projects 4, e.g. `P/M32130.lean`
367:     - `w439130.w772194.v898168` — variants 1, instances 4, projects 4, e.g. `P/M46124.lean`
368:     - `w439130.w772194.v929928` — variants 1, instances 3, projects 3, e.g. `P/M03537.lean`
369:     - `w439130.w772194.v943182` — variants 1, instances 3, projects 3, e.g. `P/M72681.lean`
370:     - `w439130.w772194.w009046` — variants 1, instances 2, projects 2, e.g. `P/M10751.lean`
371:     - `w439130.w772194.w042943` — variants 1, instances 2, projects 2, e.g. `P/M33116.lean`
372:     - `w439130.w772194.w055871` — variants 1, instances 3, projects 3, e.g. `P/M39666.lean`
373:     - `w439130.w772194.w083590` — variants 1, instances 3, projects 3, e.g. `P/M51161.lean`
374:     - `w439130.w772194.w109341` — variants 1, instances 4, projects 4, e.g. `P/M29184.lean`
375:     - `w439130.w772194.w112967` — variants 1, instances 3, projects 3, e.g. `P/M85454.lean`
376:     - `w439130.w772194.w123129` — variants 1, instances 3, projects 3, e.g. `P/M48417.lean`
377:     - `w439130.w772194.w132436` — variants 1, instances 4, projects 4, e.g. `P/M49577.lean`
378:     - `w439130.w772194.w141243` — variants 1, instances 3, projects 3, e.g. `P/M37748.lean`
379:     - `w439130.w772194.w150944` — variants 1, instances 3, projects 3, e.g. `P/M17390.lean`
380:     - `w439130.w772194.w152534` — variants 1, instances 3, projects 3, e.g. `P/M55667.lean`
381:     - `w439130.w772194.w168665` — variants 1, instances 4, projects 4, e.g. `P/M51402.lean`
382:     - `w439130.w772194.w170071` — variants 1, instances 3, projects 3, e.g. `P/M50921.lean`
383:     - `w439130.w772194.w173402` — variants 1, instances 4, projects 4, e.g. `P/M91780.lean`
384:     - `w439130.w772194.w182158` — variants 1, instances 3, projects 3, e.g. `P/M34036.lean`
385:     - `w439130.w772194.w191466` — variants 1, instances 3, projects 3, e.g. `P/M37545.lean`
386:     - `w439130.w772194.w199189` — variants 1, instances 3, projects 3, e.g. `P/M12396.lean`
387:     - `w439130.w772194.w212213` — variants 1, instances 4, projects 4, e.g. `P/M54121.lean`
388:     - `w439130.w772194.w214748` — variants 1, instances 3, projects 3, e.g. `P/M30166.lean`
389:     - `w439130.w772194.w236977` — variants 1, instances 3, projects 3, e.g. `P/M93259.lean`
390:     - `w439130.w772194.w238023` — variants 1, instances 3, projects 3, e.g. `P/M79275.lean`
391:     - `w439130.w772194.w238970` — variants 1, instances 3, projects 3, e.g. `P/M46793.lean`
392:     - `w439130.w772194.w243892` — variants 1, instances 3, projects 3, e.g. `P/M65134.lean`
393:     - `w439130.w772194.w252961` — variants 1, instances 3, projects 3, e.g. `P/M81747.lean`
394:     - `w439130.w772194.w253198` — variants 1, instances 3, projects 3, e.g. `P/M05146.lean`
395:     - `w439130.w772194.w254185` — variants 1, instances 3, projects 3, e.g. `P/M55185.lean`
396:     - `w439130.w772194.w257140` — variants 1, instances 4, projects 4, e.g. `P/M46755.lean`
397:     - `w439130.w772194.w261947` — variants 1, instances 4, projects 4, e.g. `P/M19316.lean`
398:     - `w439130.w772194.w266607` — variants 1, instances 3, projects 3, e.g. `P/M51099.lean`
399:     - `w439130.w772194.w269796` — variants 1, instances 3, projects 3, e.g. `P/M65620.lean`
400:     - `w439130.w772194.w283975` — variants 1, instances 3, projects 3, e.g. `P/M14293.lean`
401:     - `w439130.w772194.w292218` — variants 1, instances 3, projects 3, e.g. `P/M23579.lean`
402:     - `w439130.w772194.w306359` — variants 1, instances 3, projects 3, e.g. `P/M97333.lean`
403:     - `w439130.w772194.w306922` — variants 1, instances 3, projects 3, e.g. `P/M42171.lean`
404:     - `w439130.w772194.w315042` — variants 1, instances 3, projects 3, e.g. `P/M22345.lean`
405:     - `w439130.w772194.w315771` — variants 1, instances 3, projects 3, e.g. `P/M80865.lean`
406:     - `w439130.w772194.w316222` — variants 1, instances 3, projects 3, e.g. `P/M17886.lean`
407:     - `w439130.w772194.w348854` — variants 1, instances 3, projects 3, e.g. `P/M55563.lean`
408:     - `w439130.w772194.w365574` — variants 1, instances 3, projects 3, e.g. `P/M37953.lean`
409:     - `w439130.w772194.w421913` — variants 1, instances 3, projects 3, e.g. `P/M76303.lean`
410:     - `w439130.w772194.w430837` — variants 1, instances 4, projects 4, e.g. `P/M03557.lean`
411:     - `w439130.w772194.w439481` — variants 1, instances 3, projects 3, e.g. `P/M25726.lean`
412:     - `w439130.w772194.w440607` — variants 1, instances 4, projects 4, e.g. `P/M93819.lean`
413:     - `w439130.w772194.w443574` — variants 1, instances 3, projects 3, e.g. `P/M73561.lean`
414:     - `w439130.w772194.w448929` — variants 1, instances 3, projects 3, e.g. `P/M82906.lean`
415:     - `w439130.w772194.w451214` — variants 1, instances 3, projects 3, e.g. `P/M66452.lean`
416:     - `w439130.w772194.w486443` — variants 1, instances 4, projects 4, e.g. `P/M88406.lean`
417:     - `w439130.w772194.w503190` — variants 1, instances 3, projects 3, e.g. `P/M19806.lean`
418:     - `w439130.w772194.w532037` — variants 1, instances 3, projects 3, e.g. `P/M15255.lean`
419:     - `w439130.w772194.w533971` — variants 1, instances 3, projects 3, e.g. `P/M77905.lean`
420:     - `w439130.w772194.w556991` — variants 1, instances 3, projects 3, e.g. `P/M39576.lean`
421:     - `w439130.w772194.w564641` — variants 1, instances 4, projects 4, e.g. `P/M55136.lean`
422:     - `w439130.w772194.w581459` — variants 1, instances 3, projects 3, e.g. `P/M30322.lean`
423:     - `w439130.w772194.w584738` — variants 1, instances 3, projects 3, e.g. `P/M46212.lean`
424:     - `w439130.w772194.w602534` — variants 1, instances 3, projects 3, e.g. `P/M49634.lean`
425:     - `w439130.w772194.w604942` — variants 1, instances 3, projects 3, e.g. `P/M43547.lean`
426:     - `w439130.w772194.w617419` — variants 1, instances 3, projects 3, e.g. `P/M04960.lean`
427:     - `w439130.w772194.w618467` — variants 1, instances 4, projects 4, e.g. `P/M58735.lean`
428:     - `w439130.w772194.w645604` — variants 1, instances 3, projects 3, e.g. `P/M34795.lean`
429:     - `w439130.w772194.w648255` — variants 1, instances 3, projects 3, e.g. `P/M50942.lean`
430:     - `w439130.w772194.w662324` — variants 1, instances 3, projects 3, e.g. `P/M57925.lean`
431:     - `w439130.w772194.w683871` — variants 1, instances 4, projects 4, e.g. `P/M20843.lean`
432:     - `w439130.w772194.w688134` — variants 1, instances 3, projects 3, e.g. `P/M04709.lean`
433:     - `w439130.w772194.w688581` — variants 1, instances 3, projects 3, e.g. `P/M00215.lean`
434:     - `w439130.w772194.w696982` — variants 1, instances 3, projects 3, e.g. `P/M66511.lean`
435:     - `w439130.w772194.w698217` — variants 1, instances 3, projects 3, e.g. `P/M11782.lean`
436:     - `w439130.w772194.w700551` — variants 1, instances 3, projects 3, e.g. `P/M02277.lean`
437:     - `w439130.w772194.w717526` — variants 1, instances 3, projects 3, e.g. `P/M48976.lean`
438:     - `w439130.w772194.w726277` — variants 1, instances 3, projects 3, e.g. `P/M03165.lean`
439:     - `w439130.w772194.w731832` — variants 1, instances 3, projects 3, e.g. `P/M28992.lean`
440:     - `w439130.w772194.w736392` — variants 1, instances 4, projects 4, e.g. `P/M27724.lean`
441:     - `w439130.w772194.w755814` — variants 1, instances 4, projects 4, e.g. `P/M08327.lean`
442:     - `w439130.w772194.w762680` — variants 1, instances 3, projects 3, e.g. `P/M39109.lean`
443:     - `w439130.w772194.w767960` — variants 1, instances 3, projects 3, e.g. `P/M47531.lean`
444:     - `w439130.w772194.w770340` — variants 1, instances 3, projects 3, e.g. `P/M86090.lean`
445:     - `w439130.w772194.w775668` — variants 1, instances 4, projects 4, e.g. `P/M66906.lean`
446:     - `w439130.w772194.w782822` — variants 1, instances 3, projects 3, e.g. `P/M89577.lean`
447:     - `w439130.w772194.w783815` — variants 1, instances 3, projects 3, e.g. `P/M52220.lean`
448:     - `w439130.w772194.w813392` — variants 1, instances 3, projects 3, e.g. `P/M90815.lean`
449:     - `w439130.w772194.w819991` — variants 1, instances 3, projects 3, e.g. `P/M10385.lean`
450:     - `w439130.w772194.w819994` — variants 1, instances 3, projects 3, e.g. `P/M86249.lean`
451:     - `w439130.w772194.w830981` — variants 1, instances 4, projects 4, e.g. `P/M46005.lean`
452:     - `w439130.w772194.w832708` — variants 1, instances 3, projects 3, e.g. `P/M85013.lean`
453:     - `w439130.w772194.w848706` — variants 1, instances 3, projects 3, e.g. `P/M09200.lean`
454:     - `w439130.w772194.w855951` — variants 1, instances 3, projects 3, e.g. `P/M53238.lean`
455:     - `w439130.w772194.w871986` — variants 1, instances 3, projects 3, e.g. `P/M43691.lean`
456:     - `w439130.w772194.w876983` — variants 1, instances 4, projects 4, e.g. `P/M81315.lean`
457:     - `w439130.w772194.w880490` — variants 1, instances 3, projects 3, e.g. `P/M16823.lean`
458:     - `w439130.w772194.w880512` — variants 1, instances 4, projects 4, e.g. `P/M37752.lean`
459:     - `w439130.w772194.w882431` — variants 1, instances 3, projects 3, e.g. `P/M03153.lean`
460:     - `w439130.w772194.w894332` — variants 1, instances 3, projects 3, e.g. `P/M71822.lean`
461:     - `w439130.w772194.w899319` — variants 1, instances 3, projects 3, e.g. `P/M97394.lean`
462:     - `w439130.w772194.w899848` — variants 1, instances 3, projects 3, e.g. `P/M10816.lean`
463:     - `w439130.w772194.w909579` — variants 1, instances 3, projects 3, e.g. `P/M08374.lean`
464:     - `w439130.w772194.w922196` — variants 1, instances 3, projects 3, e.g. `P/M62138.lean`
465:     - `w439130.w772194.w933697` — variants 1, instances 2, projects 2, e.g. `P/M68833.lean`
466:     - `w439130.w772194.w955414` — variants 1, instances 3, projects 3, e.g. `P/M17447.lean`
467:     - `w439130.w772194.w967906` — variants 1, instances 3, projects 3, e.g. `P/M19624.lean`
468:     - `w439130.w772194.w992875` — variants 1, instances 3, projects 3, e.g. `P/M75577.lean`
469:   - `w439130.w285463` — variants 343, instances 536, projects 3, e.g. `P/M00588.lean`
470:     - `w439130.w285463.v861911` — variants 81, instances 81, projects 1, e.g. `P/M01215.lean`
471:     - `w439130.w285463.v296206` — variants 50, instances 50, projects 1, e.g. `P/M01291.lean`
472:     - `w439130.w285463.w733139` — variants 15, instances 15, projects 1, e.g. `P/M07955.lean`
473:     - `w439130.w285463.w919280` — variants 2, instances 2, projects 1, e.g. `P/M19765.lean`
474:     - `w439130.w285463.Pair` — variants 1, instances 1, projects 1, e.g. `P/M43151.lean`
475:     - `w439130.w285463.v174531` — variants 1, instances 1, projects 1, e.g. `P/M42001.lean`
476:     - `w439130.w285463.w006811` — variants 1, instances 3, projects 3, e.g. `P/M80216.lean`
477:     - `w439130.w285463.w011270` — variants 1, instances 3, projects 3, e.g. `P/M19318.lean`
478:     - `w439130.w285463.w011478` — variants 1, instances 3, projects 3, e.g. `P/M44525.lean`
479:     - `w439130.w285463.w018274` — variants 1, instances 1, projects 1, e.g. `P/M68331.lean`
480:     - `w439130.w285463.w019917` — variants 1, instances 1, projects 1, e.g. `P/M38609.lean`
481:     - `w439130.w285463.w025514` — variants 1, instances 1, projects 1, e.g. `P/M08581.lean`
482:     - `w439130.w285463.w027509` — variants 1, instances 1, projects 1, e.g. `P/M12193.lean`
483:     - `w439130.w285463.w032964` — variants 1, instances 3, projects 3, e.g. `P/M04791.lean`
484:     - `w439130.w285463.w036697` — variants 1, instances 1, projects 1, e.g. `P/M62503.lean`
485:     - `w439130.w285463.w058759` — variants 1, instances 1, projects 1, e.g. `P/M79166.lean`
486:     - `w439130.w285463.w060860` — variants 1, instances 1, projects 1, e.g. `P/M83474.lean`
487:     - `w439130.w285463.w072640` — variants 1, instances 1, projects 1, e.g. `P/M46163.lean`
488:     - `w439130.w285463.w079432` — variants 1, instances 3, projects 3, e.g. `P/M32874.lean`
489:     - `w439130.w285463.w084062` — variants 1, instances 3, projects 3, e.g. `P/M51742.lean`
490:     - `w439130.w285463.w093951` — variants 1, instances 3, projects 3, e.g. `P/M97955.lean`
491:     - `w439130.w285463.w108146` — variants 1, instances 1, projects 1, e.g. `P/M57685.lean`
492:     - `w439130.w285463.w126043` — variants 1, instances 3, projects 3, e.g. `P/M36948.lean`
493:     - `w439130.w285463.w126372` — variants 1, instances 1, projects 1, e.g. `P/M82213.lean`
494:     - `w439130.w285463.w135718` — variants 1, instances 3, projects 3, e.g. `P/M02762.lean`
495:     - `w439130.w285463.w145278` — variants 1, instances 3, projects 3, e.g. `P/M59386.lean`
496:     - `w439130.w285463.w150525` — variants 1, instances 1, projects 1, e.g. `P/M89675.lean`
497:     - `w439130.w285463.w155463` — variants 1, instances 1, projects 1, e.g. `P/M15544.lean`
498:     - `w439130.w285463.w159766` — variants 1, instances 3, projects 3, e.g. `P/M15845.lean`
499:     - `w439130.w285463.w177317` — variants 1, instances 1, projects 1, e.g. `P/M54355.lean`
500:     - `w439130.w285463.w183839` — variants 1, instances 3, projects 3, e.g. `P/M15189.lean`
501:     - `w439130.w285463.w189198` — variants 1, instances 3, projects 3, e.g. `P/M12356.lean`
502:     - `w439130.w285463.w201363` — variants 1, instances 3, projects 3, e.g. `P/M90892.lean`
503:     - `w439130.w285463.w208223` — variants 1, instances 3, projects 3, e.g. `P/M49099.lean`
504:     - `w439130.w285463.w220379` — variants 1, instances 3, projects 3, e.g. `P/M96970.lean`
505:     - `w439130.w285463.w221399` — variants 1, instances 3, projects 3, e.g. `P/M29163.lean`
506:     - `w439130.w285463.w233989` — variants 1, instances 1, projects 1, e.g. `P/M47672.lean`
507:     - `w439130.w285463.w237915` — variants 1, instances 1, projects 1, e.g. `P/M22395.lean`
508:     - `w439130.w285463.w249073` — variants 1, instances 3, projects 3, e.g. `P/M61576.lean`
509:     - `w439130.w285463.w254182` — variants 1, instances 3, projects 3, e.g. `P/M29675.lean`
510:     - `w439130.w285463.w264294` — variants 1, instances 3, projects 3, e.g. `P/M92479.lean`
511:     - `w439130.w285463.w304662` — variants 1, instances 3, projects 3, e.g. `P/M99835.lean`
512:     - `w439130.w285463.w316757` — variants 1, instances 3, projects 3, e.g. `P/M63278.lean`
513:     - `w439130.w285463.w321270` — variants 1, instances 1, projects 1, e.g. `P/M44096.lean`
514:     - `w439130.w285463.w328135` — variants 1, instances 3, projects 3, e.g. `P/M53458.lean`
515:     - `w439130.w285463.w332161` — variants 1, instances 3, projects 3, e.g. `P/M86553.lean`
516:     - `w439130.w285463.w334471` — variants 1, instances 1, projects 1, e.g. `P/M26022.lean`
517:     - `w439130.w285463.w377668` — variants 1, instances 1, projects 1, e.g. `P/M47535.lean`
518:     - `w439130.w285463.w383983` — variants 1, instances 1, projects 1, e.g. `P/M06752.lean`
519:     - `w439130.w285463.w401690` — variants 1, instances 1, projects 1, e.g. `P/M64906.lean`
520:     - `w439130.w285463.w403364` — variants 1, instances 3, projects 3, e.g. `P/M76417.lean`
521:     - `w439130.w285463.w406939` — variants 1, instances 3, projects 3, e.g. `P/M00588.lean`
522:     - `w439130.w285463.w411065` — variants 1, instances 3, projects 3, e.g. `P/M39617.lean`
523:     - `w439130.w285463.w412223` — variants 1, instances 3, projects 3, e.g. `P/M82591.lean`
524:     - `w439130.w285463.w415987` — variants 1, instances 1, projects 1, e.g. `P/M86727.lean`
525:     - `w439130.w285463.w421549` — variants 1, instances 1, projects 1, e.g. `P/M25262.lean`
526:     - `w439130.w285463.w425698` — variants 1, instances 1, projects 1, e.g. `P/M22868.lean`
527:     - `w439130.w285463.w431519` — variants 1, instances 1, projects 1, e.g. `P/M80426.lean`
528:     - `w439130.w285463.w433318` — variants 1, instances 3, projects 3, e.g. `P/M53328.lean`
529:     - `w439130.w285463.w433511` — variants 1, instances 3, projects 3, e.g. `P/M67795.lean`
530:     - `w439130.w285463.w435127` — variants 1, instances 1, projects 1, e.g. `P/M73733.lean`
531:     - `w439130.w285463.w443911` — variants 1, instances 3, projects 3, e.g. `P/M30679.lean`
532:     - `w439130.w285463.w456133` — variants 1, instances 1, projects 1, e.g. `P/M48364.lean`
533:     - `w439130.w285463.w464259` — variants 1, instances 1, projects 1, e.g. `P/M20636.lean`
534:     - `w439130.w285463.w486307` — variants 1, instances 3, projects 3, e.g. `P/M24356.lean`
535:     - `w439130.w285463.w494228` — variants 1, instances 3, projects 3, e.g. `P/M93053.lean`
536:     - `w439130.w285463.w554717` — variants 1, instances 1, projects 1, e.g. `P/M68052.lean`
537:     - `w439130.w285463.w563771` — variants 1, instances 1, projects 1, e.g. `P/M05152.lean`
538:     - `w439130.w285463.w578068` — variants 1, instances 3, projects 3, e.g. `P/M27178.lean`
539:     - `w439130.w285463.w616407` — variants 1, instances 3, projects 3, e.g. `P/M34897.lean`
540:     - `w439130.w285463.w620543` — variants 1, instances 3, projects 3, e.g. `P/M05928.lean`
541:     - `w439130.w285463.w624375` — variants 1, instances 3, projects 3, e.g. `P/M53799.lean`
542:     - `w439130.w285463.w630571` — variants 1, instances 1, projects 1, e.g. `P/M32786.lean`
543:     - `w439130.w285463.w632971` — variants 1, instances 3, projects 3, e.g. `P/M58721.lean`
544:     - `w439130.w285463.w643677` — variants 1, instances 3, projects 3, e.g. `P/M18708.lean`
545:     - `w439130.w285463.w657951` — variants 1, instances 3, projects 3, e.g. `P/M48554.lean`
546:     - `w439130.w285463.w665558` — variants 1, instances 3, projects 3, e.g. `P/M81388.lean`
547:     - `w439130.w285463.w665791` — variants 1, instances 1, projects 1, e.g. `P/M06351.lean`
[Output truncated. Continue reading with offset: 548]

---

## Assistant

_Thinking:_



**Tool: read**

**Input:**
```json
{
  "path": "tools/q_names.py",
  "offset": 576
}
```

Read file tools/q_names.py, lines 576-758
576:     "w780040": ("arith_bound", "medium", "the (M+1)^2 arithmetic bound for the elimination (see statement in Q/M36501)"),
577:     "v657442": ("exists_multiplicative", "medium", "a Subadditive psi with psi 1 = 1 dominates a multiplicative phi on R"),
578:     "w392675": ("extend", "medium", "extend a Multiplicative phi to a larger index type W (see statement)"),
579:     "w922092": ("sum_eq", "medium", "the two-step sum of d over a range splits as k * d a b + (k'-k) * d x b"),
580:     "w806549": ("coeff_le_natDegree", "medium", "a y <= natDegree (isolateMap y P) for a in support P"),
581:     "w449574": ("isolateMap_taylor", "medium", "isolateMap of tau P is a Taylor shift (see statement)"),
582:     "w453991": ("spec_axioms", "medium", "Spec K satisfies the MetricLike axioms (w879582 (Spec K))"),
583:     "v458770": ("boolSign", "high", "if b then 1 else -1 in a field"),
584:     "w367174": ("add_left", "medium", "walsh is additive in the left argument"),
585:     "w772122": ("comm_walsh", "medium", "walsh is symmetric"),
586:     "w512891": ("add_right", "medium", "walsh is additive in the right argument"),
587:     "w505103": ("exists_boolSign", "medium", "walsh values are +/-1"),
588:     "w754693": ("mul_self", "medium", "walsh x y * walsh x y = 1"),
589:     "w879925": ("orthogonal", "high", "walsh orthogonality: averaged matrix product is ind (x = y)"),
590:     "w165958": ("rankOf_inj", "medium", "rankOf is injective on S (the same leaf is also a field of SubstSystem, documented in Q-overview)"),
591:     "v925346": ("coeff_zero", "high", "coefficient of the zero polynomial is 0"),
592:     "w670675": ("coeff_congr", "high", "equal polynomials have equal coefficients"),
593:     # --- private helpers present only in the alternate Q variant (project-zilber-pink / project-zeros) ---
594:     "w675101": ("sylvester_of_le", "medium", "ALT-VARIANT private: a predicate on coefficients up to i passes to Sylvester entries"),
595:     "w351926": ("mul_le_two", "medium", "ALT-VARIANT private ENNReal: c * s * P' <= P with s >= 1/2 gives c * P' <= 2 * P"),
596:     "w618234": ("prod_inv_le", "low", "ALT-VARIANT private ENNReal product bound (see statement)"),
597:     "w941600": ("ennreal_mul_le", "low", "ALT-VARIANT private ENNReal rearrangement of two product inequalities"),
598:     "w245635": ("isolate_X_cases", "medium", "ALT-VARIANT private: isolate v (X u) by cases u = v"),
599:     "w890284": ("isolate_C", "medium", "ALT-VARIANT private: isolate v (C a) = C (C a)"),
600:     "w921253": ("memI_monomial_of_X0", "medium", "ALT-VARIANT private: memI for wittMonomial from the (i,0) hypothesis"),
601:     "w742869": ("le_of_pow_bracket", "medium", "ALT-VARIANT private: a <= b by bracketing powers between 2^k and N^n"),
602:     "w661731": ("mem_filSubring_iff", "medium", "ALT-VARIANT private: filSubring membership unfolds"),
603:     "w127928": ("coeff_add_of_vanishing", "medium", "ALT-VARIANT private: coeff of L + H at j when H vanishes below j"),
604:     "w381316": ("split_at", "medium", "ALT-VARIANT private: a Witt vector splits at coefficient j"),
605:     "w121695": ("mul_f", "medium", "ALT-VARIANT private: (S * T).f = pairProd S.f T.f"),
606:     "w933276": ("one_f", "medium", "ALT-VARIANT private: (1 : Bundle).f is constantly 1"),
607:     "w760286": ("tsum_indicator_encard", "medium", "ALT-VARIANT private: tsum of an indicator is the encard"),
608:     "v229617": ("Z_mul_left", "medium", "ALT-VARIANT private: Z n (x * y) from Z n x"),
609:     "v442004": ("arith_identity", "low", "ALT-VARIANT private: 2 (k q) - q = (2k - 1) q"),
610:     "w212749": ("derivCoeff_eq_zero", "medium", "ALT-VARIANT private: derivCoeff delta P = 0 when all coeff derivatives vanish"),
611:     "w947006": ("prefixSet_sdiff", "medium", "ALT-VARIANT private: prefixSet i (j+1) \\ {(i,j)} = prefixSet i j"),
612:     "w871791": ("spec_comm", "medium", "ALT-VARIANT private: Spec distances are symmetric"),
613:     "v688780": ("range_supported_iff", "medium", "ALT-VARIANT private: range of the supported-subring subtype maps iff coefficients supported"),
614:     "w051033": ("expFinsupp_support_le", "medium", "ALT-VARIANT private: support of expFinsupp lies in the box"),
615:     "w248910": ("pairList_sortList_all_one", "medium", "ALT-VARIANT private: all comparators in pairList/sortList have head bit 1"),
616:     "w697365": ("zmod_two_cases", "medium", "ALT-VARIANT private: every ZMod 2 element is 0 or 1"),
617:     "w856614": ("ghostComponent_eq_sum", "medium", "ALT-VARIANT private: ghostComponent formula as a sum"),
618: }
619: 
620: # Full-name overrides for contested/reused leaves: full obfuscated name ->
621: # (proposed leaf name, confidence)
622: FULL_NAMES: dict[str, tuple[str, str]] = {
623:     # v121055 in three contexts
624:     "w552359.v949032.v121055": ("of_mulFactor", "medium"),
625:     "w548559.w903179.w584355.v121055": ("sub", "high"),
626:     "w552359.v100803.v121055": ("mono_of_sub", "medium"),
627:     # v376620 transfer lemmas in three contexts
628:     "v921748.M.w488775.v376620": ("of_close", "medium"),
629:     "w552359.w557501.v376620": ("sum_of_card", "medium"),
630:     "w933934.w153461.v376620": ("comp", "medium"),
631:     # w220534: Witt base-change def vs two lemmas
632:     "w548559.w220534": ("baseChange", "high"),
633:     "w548559.w265716.w220534": ("baseChange_memI", "medium"),
634:     "w933934.w943200.w220534": ("card_le_pow_self", "medium"),
635:     # w317477: Witt var vector vs triple equality indicator
636:     "w548559.w317477": ("varWitt", "high"),
637:     "w552359.w317477": ("eqIndTriple", "high"),
638:     # w488775: tangent germ vs parameter type abbrev
639:     "v921748.M.w488775": ("tangentCurve", "medium"),
640:     "w933934.w488775": ("paramType", "low"),
641:     # w499190: prefix set vs counting weight function
642:     "w548559.w903179.w499190": ("prefixSet", "medium"),
643:     "w548559.w992120.w499190": ("constraintWt", "medium"),
644:     # v609327: Base geodesic extension vs saturation exactness
645:     "w552359.Base.v609327": ("extendGeodesic", "medium"),
646:     "w451774.w207321.v609327": ("satExact", "medium"),
647:     # v233583: tsum formula vs ev membership
648:     "w548559.w137641.v233583": ("tsum_comm", "medium"),
649:     "w548559.w786859.v233583": ("ev_mem_loc", "medium"),
650:     # w431753 in two namespaces
651:     "w552359.w467740.w431753": ("fourKernel_le", "medium"),
652:     "v921748.w431753": ("fourKernel_le'", "medium"),
653:     # v419109 also appears as a plain lemma name w948? refl context in M38425 is v949032.v419109 (covered by LEAF refl)
654:     "w548559.w790130.v036057": ("memI_of_memR_at", "medium"),  # ALT-VARIANT private; leaf v036057 also = Cone.subcone
655:     # w165958: rank injectivity lemma here; the w633124 field of the same leaf is documented in Q-overview only
656:     # cat in M92097 is already readable (lemma cat), no override needed.
657: }
658: 
659: # Obfuscated namespace path -> (readable path, confidence)
660: # Readable paths are invented descriptive names (see docs/Q-overview.md).
661: NAMESPACE_NAMES: dict[str, tuple[str, str]] = {
662:     "Comp": ("Comp", "exact"),
663:     "W": ("W", "exact"),
664:     "w552359": ("Kernel", "medium"),
665:     "w552359.w105355": ("Kernel.Sort", "medium"),
666:     "w548559": ("Witt", "medium"),
667:     "v921748": ("Metric", "medium"),
668:     "v921748.M": ("Metric.M", "medium"),
669:     "w933934": ("Perm", "medium"),
670:     "w451774": ("Sat", "low"),
671:     "w451774.w207321": ("Sat.Line", "low"),
672:     "w983227": ("FinField", "low"),
673:     "w548559.w207321": ("Witt.Series", "medium"),
674:     "w548559.w204929": ("Witt.Weight", "medium"),
675:     "w548559.w903179": ("Witt.Deriv", "medium"),
676:     "w548559.v463352": ("Witt.Subring", "medium"),
677:     "w548559.w544864": ("Witt.PolyFil", "medium"),
678:     "w548559.w582300": ("Witt.Basis", "medium"),
679:     "w548559.w557959": ("Witt.Bounded", "medium"),
680:     "w548559.w647649": ("Witt.Shift", "medium"),
681:     "w548559.w786859": ("Witt.Pole", "medium"),
682:     "w548559.w711835": ("Witt.Elimination", "medium"),
683:     "w548559.w107842": ("Witt.Local", "medium"),
684:     "w548559.w992120": ("Witt.Count", "medium"),
685:     "w548559.w137641": ("Witt.Summing", "low"),
686:     "w548559.w613796": ("Witt.Ghost", "medium"),
687:     "w548559.w071471": ("Witt.Degree", "medium"),
688:     "w548559.w023155": ("Witt.ProdBounds", "medium"),
689:     "w548559.v028199": ("Witt.SeriesBounds", "medium"),
690:     "w548559.w683905": ("Witt.Rename", "medium"),
691:     "w548559.w867448": ("Witt.Truncate", "medium"),
692: }
693: 
694: # Q module -> (readable module path, one-line summary, confidence)
695: MODULE_NAMES: dict[str, tuple[str, str, str]] = {
696:     "Q.M04127": ("Q.W.Bit", "W.F = ZMod 2", "high"),
697:     "Q.M15940": ("Q.Kernel.Basic", "subord relation, sumOf, Cube abbrev, Walsh matrix", "high"),
698:     "Q.M19235": ("Q.Kernel.Cone", "Cone structure and slice/multiplicative existence lemmas", "high"),
699:     "Q.M65999": ("Q.Metric.Axioms", "MetricLike axioms, isometric lines, distance profiles, tangent quotient, flattening", "high"),
700:     "Q.M94296": ("Q.Witt.CoeffZero", "two trivial MvPolynomial coefficient lemmas in the Witt root namespace", "high"),
701:     "Q.M96161": ("Q.Metric.CoeffDecomp", "permanent-like matrix coefficients, H polynomials, identity decomposition", "medium"),
702:     "Q.M17382": ("Q.Comp.Basic", "Comp indicator, one-coordinate dependence, binary encoding", "high"),
703:     "Q.M32042": ("Q.Witt.Defs", "Filtration, weights on V n = Fin n x Nat, Witt-vector defs, SubstSystem, counting series", "high"),
704:     "Q.M36501": ("Q.Witt.EliminationBound", "one numeric bound (8 (M+1)^2) used by the elimination theorem", "medium"),
705:     "Q.M38425": ("Q.Kernel.Seminorm", "subordination lemmas, indicator, bundled kernels, Subadditive/Multiplicative seminorms", "high"),
706:     "Q.M15210": ("Q.Witt.Series", "ENNReal geometric-series inequalities for wtSeries", "high"),
707:     "Q.M18194": ("Q.Witt.WeightDegree", "wtDegLE/wtDegGE algebra, homogenization, mvFiltration, aeval membership", "high"),
708:     "Q.M19258": ("Q.Witt.ThetaDeriv", "isolateVar, coefficient subalgebras, coefficientwise derivation", "high"),
709:     "Q.M29380": ("Q.Kernel.LogDist", "triple-equality indicator, log-distance g/d and their metric properties", "high"),
710:     "Q.M49862": ("Q.Witt.SeriesKernel", "tail series identities and a kernel-vector existence lemma", "medium"),
711:     "Q.M72748": ("Q.Perm.Depends", "dependsLE (<= A coordinates) and cardPowLE predicate families", "high"),
712:     "Q.M82482": ("Q.Comp.Decode", "decode inverse to encode and a residue-counting bound", "high"),
713:     "Q.M90070": ("Q.Witt.GhostCoeff", "Witt ghost-component coefficient identities", "high"),
714:     "Q.M07981": ("Q.Witt.Resultant", "resultant bounds under Taylor shifts and Sylvester matrices", "high"),
715:     "Q.M11001": ("Q.Witt.IsolateVar", "isolateVar/isolateMap and coefficient degree bounds", "high"),
716:     "Q.M28248": ("Q.Witt.PolyFiltration", "polyFiltration on polynomials in X and SubstSystem consequences", "high"),
717:     "Q.M28478": ("Q.Witt.DegreeFactor", "weighted-degree power/one lemmas and the gen/split factorizations", "high"),
718:     "Q.M31110": ("Q.Witt.WittSubring", "coeffScale/teichmuller multiplication, graded subrings, memI closure lemmas", "high"),
719:     "Q.M38002": ("Q.Witt.LocalFiltration", "local filtration at a point of RatFunc, Loc structure, divisibility of coefficients", "high"),
720:     "Q.M56457": ("Q.Witt.ProdBounds", "double-factorial/product bounds and wtSeries comparisons at z^(2T)=2^-1", "medium"),
721:     "Q.M56470": ("Q.Witt.DerivationMain", "the derivation D on Witt variables: support, independence, kernel consequences", "high"),
722:     "Q.M01956": ("Q.Perm.SortingSpec", "comparator step, sorts predicate, sorting-existence statement", "high"),
723:     "Q.M38184": ("Q.Kernel.PowTwoCast", "one cast lemma for powers of two", "high"),
724:     "Q.M46942": ("Q.Perm.Config", "Config record and the boundFn capacity estimates", "medium"),
725:     "Q.M54146": ("Q.Witt.Elimination", "the elim theorem: a common structured factor at lower rank", "high"),
726:     "Q.M54411": ("Q.Witt.Basis", "Verschiebung basis Witt vectors, Z predicate, memI/memR transfers", "high"),
727:     "Q.M57844": ("Q.Witt.SeriesBounds", "wtSeries monotonicity/nonvanishing and the exists_wtSeries_bound statement", "medium"),
728:     "Q.M79276": ("Q.Kernel.Walsh", "sign function and Walsh matrix bicharacter/orthogonality lemmas", "high"),
729:     "Q.M97701": ("Q.Witt.EvalCompat", "ev/trans/shift/matAct compatibility under ring maps", "high"),
730:     "Q.M05996": ("Q.Perm.PermBasics", "Lift for permutation systems, a coloring lemma, counting/Cauchy-Schwarz lemmas", "medium"),
731:     "Q.M28486": ("Q.Witt.BoundedFiltration", "boundedFiltration and memI/memR membership of variable Witt vectors", "high"),
732:     "Q.M43683": ("Q.Witt.TruncatePow", "truncation of powers of Witt vectors", "medium"),
733:     "Q.M63624": ("Q.Witt.Shift", "shift/trans systems, homogeneousFiltration, derivOfShift, SubstSystem instance", "high"),
734:     "Q.M67946": ("Q.Kernel.IndicatorZero", "indicator of a false proposition is 0", "high"),
735:     "Q.M77866": ("Q.Witt.ExistsH", "exists D/H with vanishing constant-coefficient control", "medium"),
736:     "Q.M87013": ("Q.Kernel.Sort", "comparator lists: pairList/sortList/mergeList sorting proof", "high"),
737:     "Q.M04138": ("Q.Perm.Labels", "label/quad/triple types and their permutations for the encoding", "low"),
738:     "Q.M15507": ("Q.Kernel.WalshFourier", "Walsh orthogonality over R, Fourier expansion, shift existence", "high"),
739:     "Q.M49307": ("Q.Kernel.Extension", "up/push for kernels and extension of multiplicative seminorms", "high"),
740:     "Q.M63779": ("Q.Witt.PoleWeight", "shifted pole weight and the ev membership theorem at a Loc", "medium"),
741:     "Q.M85062": ("Q.Witt.Counting", "bounded exponents, polyOf, constraint types, exists_goodPoly", "medium"),
742:     "Q.M09019": ("Q.Kernel.Nu", "nu' seminorm from subordination counts and the domination bound", "high"),
743:     "Q.M10576": ("Q.Perm.ProdPerm", "product permutations via embeddings and a port choice function", "medium"),
744:     "Q.M62093": ("Q.Witt.RenameDegree", "descending a bounded-degree polynomial to fewer variables", "high"),
745:     "Q.M04940": ("Q.Kernel.EqLog", "eqInd/eqLog, subset product expansions, the quadruple condition for d", "high"),
746:     "Q.M58372": ("Q.Perm.FiberDecomp", "fiberPerms centralizer, fiberDecomp predicate, the unfold (Lift) lemma", "high"),
747:     "Q.M11302": ("Q.Kernel.Base", "Base distances from multiplicative seminorms, closure and geodesic extension", "high"),
748:     "Q.M59716": ("Q.Metric.Spec", "Spec = closure(Base); Spec is MetricLike; norm-like consequences", "high"),
749:     "Q.M76212": ("Q.Metric.Counting", "levelSet cardinalities, the key inequality, parallelogram law", "medium"),
750:     "Q.M64183": ("Q.Metric.Marginal", "marginal/restrictV kernels and CAT-style inequalities for Spec", "medium"),
751:     "Q.M92097": ("Q.Metric.CAT", "exact saturation and the CAT(0)-style betweenness inequality", "high"),
752:     "Q.M96863": ("Q.FinField.Val", "Val class packaging a finite field; opens Comp/W", "high"),
753:     "Q.M84779": ("Q.FinField.Rank", "rankOf enumeration of a subtype and its injectivity", "high"),
754:     "Q.M11462": ("Q.FinField.WalkStatement", "the walkStatement Prop (w830890)", "medium"),
755:     "Q.M63675": ("Q.FinField.Walk", "sampling shifts on the cube and the iterated walk bound proving walkStatement", "medium"),
756:     "Q.M50374": ("Q.Perm.IndicatorAgree", "indicator nonzero implies the proposition; the agreeBelow encoding predicate", "low"),
757:     "Q.M51274": ("Q.Kernel.SumOf", "sumOf closure under sums of card-many P-elements", "high"),
758: }

**Tool: shell**

**Input:**
```json
{
  "command": "python3 - << 'PY'\nimport json\nns=json.load(open('maps/namespaces.json'))\nfor k in sorted(ns): print(k, \"=>\", ns[k]['name'], ns[k]['confidence'], ns[k]['source'])\nprint(\"---modules Q---\")\nmods=json.load(open('maps/modules.json'))\nfor k in sorted(mods): print(k, mods[k]['path'])\nPY"
}
```

Comp => Comp exact file
W => W exact file
v921748 => Metric medium file
v921748.M => Metric.M medium file
w249175 => CanonicalHeights exact anchor
w258468 => UniformPoints exact anchor
w258468.v819083 => UniformPoints.PointBounds exact anchor
w341306 => SmoothHypersurfaces exact anchor
w341306.v690086 => SmoothHypersurfaces.Quantitative exact anchor
w341306.w063834 => SmoothHypersurfaces.EffectiveCase exact anchor
w351061 => AbcStatement exact anchor
w387988 => Corollaries exact anchor
w387988.w007212 => Corollaries.ConductorCount exact anchor
w387988.w430892 => Corollaries.LogCotangent exact anchor
w387988.w607049 => Corollaries.GeneratedCotangent exact anchor
w387988.w897473 => Corollaries.Curves exact anchor
w387988.w898504 => Corollaries.SumProduct exact anchor
w387988.w898504.w363232 => Corollaries.SumProduct.ExplicitConstantsForm exact anchor
w403962 => ExplicitBounds exact anchor
w403962.w179356 => ExplicitBounds.CountingFieldsBounds exact anchor
w403962.w179356.v298554 => ExplicitBounds.CountingFieldsBounds.TowerConstants exact anchor
w403962.w926509 => ExplicitBounds.RothTheorem exact anchor
w439130 => Arithmetic exact anchor
w439130.D => Arithmetic.D exact anchor
w439130.E => Arithmetic.BoundConstants exact anchor
w439130.E.w497490 => Arithmetic.BoundConstants.ConstantFamily exact anchor
w439130.Flat => Arithmetic.ConstantSlope exact anchor
w439130.V => Arithmetic.VojtaInequality exact anchor
w439130.V.w052580 => Arithmetic.VojtaInequality.SchemeSetting exact anchor
w439130.V.w052580.v107705 => Arithmetic.VojtaInequality.SchemeSetting.SearchProcedure exact anchor
w439130.V.w618655 => Arithmetic.VojtaInequality.EffectiveForm exact anchor
w439130.v262029 => Arithmetic.Variants exact anchor
w439130.v262029.w451509 => Arithmetic.Variants.ExplicitInequalities exact anchor
w439130.v262029.w451509.v502029 => Arithmetic.Variants.ExplicitInequalities.Torsion exact anchor
w439130.v274497 => Arithmetic.RelativeForm exact anchor
w439130.v447140 => Arithmetic.Roth exact anchor
w439130.v447140.v204334 => Arithmetic.Roth.Positivity exact anchor
w439130.v447140.v804606 => Arithmetic.Roth.Subspace exact anchor
w439130.v518328 => Arithmetic.HeightTransfer exact anchor
w439130.v648205 => Arithmetic.Deduction exact anchor
w439130.v648205.w308999 => Arithmetic.Deduction.RationalValues exact anchor
w439130.v648205.w519749 => Arithmetic.Deduction.SectorPacking exact anchor
w439130.v648205.w540248 => Arithmetic.Deduction.AnySector exact anchor
w439130.v648205.w626428 => Arithmetic.Deduction.BinaryValues exact anchor
w439130.w078010 => Arithmetic.FixedDegree exact anchor
w439130.w180618 => Arithmetic.CurveHeights exact anchor
w439130.w242815 => Arithmetic.PlaneOctic exact anchor
w439130.w285463 => Arithmetic.SmoothCurve exact anchor
w439130.w363232 => Arithmetic.ExplicitConstantsForm exact anchor
w439130.w408040 => Arithmetic.AmpleCotangent exact anchor
w439130.w494928 => Arithmetic.Brody exact anchor
w439130.w559789 => Arithmetic.LevelSeven exact anchor
w439130.w559789.Field => Arithmetic.LevelSeven.NumberFieldForm exact anchor
w439130.w611278 => Arithmetic.AbelianHeights exact anchor
w439130.w611278.w681870 => Arithmetic.AbelianHeights.Neron exact anchor
w439130.w611278.w864268 => Arithmetic.AbelianHeights.AbelianVariety exact anchor
w439130.w660845 => Arithmetic.IntegralPoints exact anchor
w439130.w660845.w517469 => Arithmetic.IntegralPoints.AllDegrees exact anchor
w439130.w680124 => Arithmetic.ProjectiveHeights exact anchor
w439130.w772194 => Arithmetic.Hyperbolic exact anchor
w439130.w772194.v795747 => Arithmetic.Hyperbolic.Log exact anchor
w439130.w824234 => Arithmetic.SearchHeights exact anchor
w439130.w832602 => Arithmetic.VojtaEffective exact anchor
w439130.w839823 => Arithmetic.CurveBounds exact anchor
w439130.w845435 => Arithmetic.PlaneModel exact anchor
w439130.w906888 => Arithmetic.AllDegreesForm exact anchor
w439130.w906888.v992012 => Arithmetic.AllDegreesForm.BoundedDegree exact anchor
w439130.w949381 => Arithmetic.ConstantTuple exact anchor
w451774 => Sat low file
w451774.w207321 => Sat.Line low file
w548559 => Witt medium file
w548559.v028199 => Witt.SeriesBounds medium file
w548559.v463352 => Witt.Subring medium file
w548559.w023155 => Witt.ProdBounds medium file
w548559.w071471 => Witt.Degree medium file
w548559.w107842 => Witt.Local medium file
w548559.w137641 => Witt.Summing low file
w548559.w204929 => Witt.Weight medium file
w548559.w207321 => Witt.Series medium file
w548559.w544864 => Witt.PolyFil medium file
w548559.w557959 => Witt.Bounded medium file
w548559.w582300 => Witt.Basis medium file
w548559.w613796 => Witt.Ghost medium file
w548559.w647649 => Witt.Shift medium file
w548559.w683905 => Witt.Rename medium file
w548559.w711835 => Witt.Elimination medium file
w548559.w786859 => Witt.Pole medium file
w548559.w867448 => Witt.Truncate medium file
w548559.w903179 => Witt.Deriv medium file
w548559.w992120 => Witt.Count medium file
w552359 => Kernel medium file
w552359.w105355 => Kernel.Sort medium file
w630365 => AbelianSetting exact anchor
w675311 => ProjectiveVarieties exact anchor
w675311.w124916 => ProjectiveVarieties.GeneralTypeCase exact anchor
w675311.w335229 => ProjectiveVarieties.FieldCase exact anchor
w675311.w785506 => ProjectiveVarieties.BirationalCase exact anchor
w702762 => CountingFields exact anchor
w803620 => UniformBounds exact anchor
w803620.v893965 => UniformBounds.GeneralPosition exact anchor
w848704 => DynamicalSetting exact anchor
w872523 => TorsionPoints exact anchor
w908563 => GaloisImages exact anchor
w920300 => ExtendedRiemannHypothesis exact anchor
w933934 => Perm medium file
w983227 => FinField low file
---modules Q---
Q.M01956 Q.Perm.SortingSpec
Q.M04127 Q.W.Bit
Q.M04138 Q.Perm.Labels
Q.M04940 Q.Kernel.EqLog
Q.M05996 Q.Perm.PermBasics
Q.M07981 Q.Witt.Resultant
Q.M09019 Q.Kernel.Nu
Q.M10576 Q.Perm.ProdPerm
Q.M11001 Q.Witt.IsolateVar
Q.M11302 Q.Kernel.Base
Q.M11462 Q.FinField.WalkStatement
Q.M15210 Q.Witt.Series
Q.M15507 Q.Kernel.WalshFourier
Q.M15940 Q.Kernel.Basic
Q.M17382 Q.Comp.Basic
Q.M18194 Q.Witt.WeightDegree
Q.M19235 Q.Kernel.Cone
Q.M19258 Q.Witt.ThetaDeriv
Q.M28248 Q.Witt.PolyFiltration
Q.M28478 Q.Witt.DegreeFactor
Q.M28486 Q.Witt.BoundedFiltration
Q.M29380 Q.Kernel.LogDist
Q.M31110 Q.Witt.WittSubring
Q.M32042 Q.Witt.Defs
Q.M36501 Q.Witt.EliminationBound
Q.M38002 Q.Witt.LocalFiltration
Q.M38184 Q.Kernel.PowTwoCast
Q.M38425 Q.Kernel.Seminorm
Q.M43683 Q.Witt.TruncatePow
Q.M46942 Q.Perm.Config
Q.M49307 Q.Kernel.Extension
Q.M49862 Q.Witt.SeriesKernel
Q.M50374 Q.Perm.IndicatorAgree
Q.M51274 Q.Kernel.SumOf
Q.M54146 Q.Witt.Elimination
Q.M54411 Q.Witt.Basis
Q.M56457 Q.Witt.ProdBounds
Q.M56470 Q.Witt.DerivationMain
Q.M57844 Q.Witt.SeriesBounds
Q.M58372 Q.Perm.FiberDecomp
Q.M59716 Q.Metric.Spec
Q.M62093 Q.Witt.RenameDegree
Q.M63624 Q.Witt.Shift
Q.M63675 Q.FinField.Walk
Q.M63779 Q.Witt.PoleWeight
Q.M64183 Q.Metric.Marginal
Q.M65999 Q.Metric.Axioms
Q.M67946 Q.Kernel.IndicatorZero
Q.M72748 Q.Perm.Depends
Q.M76212 Q.Metric.Counting
Q.M77866 Q.Witt.ExistsH
Q.M79276 Q.Kernel.Walsh
Q.M82482 Q.Comp.Decode
Q.M84779 Q.FinField.Rank
Q.M85062 Q.Witt.Counting
Q.M87013 Q.Kernel.Sort
Q.M90070 Q.Witt.GhostCoeff
Q.M92097 Q.Metric.CAT
Q.M94296 Q.Witt.CoeffZero
Q.M96161 Q.Metric.CoeffDecomp
Q.M96863 Q.FinField.Val
Q.M97701 Q.Witt.EvalCompat


---

## Assistant

_Thinking:_

Analyzing dependency graph and declarations for two repositories with full-path keys and hub module extraction.

Q's five toolkits are mapped and the anchor pattern is clear. Now probing w357961/w387988 in the index — sub-namespaces, hubs, and what they export to Arithmetic and project-zeros.

**Tool: shell**

**Input:**
```json
{
  "command": "python3 - << 'PY'\nimport sqlite3, json, collections\ncon=sqlite3.connect('index/repo.sqlite')\ncon.row_factory=sqlite3.Row\n# anchors for roots\nfor r in con.execute(\"SELECT readable_suffix, obfuscated, project, file FROM anchors WHERE obfuscated LIKE 'w357961%' OR obfuscated LIKE 'w387988%' OR obfuscated LIKE 'w920300%' ORDER BY obfuscated, readable_suffix\"):\n    print(dict(r))\nprint(\"---w920300 anchor roots above---\")\n# namespace summary for roots depth<=3\nfor root in ('w357961','w387988','w920300'):\n    print(f\"\\n== {root} depth<=3 by variants ==\")\n    for r in con.execute(\"SELECT ns_path, variant_count, instance_count, project_mask, example_relpath FROM namespaces_summary WHERE ns_path=? OR ns_path LIKE ? ORDER BY variant_count DESC LIMIT 80\", (root, root+'.%')):\n        depth=r['ns_path'].count('.')+1\n        if depth<=3:\n            print(f\"{r['ns_path']} var={r['variant_count']} inst={r['instance_count']} proj={bin(r['project_mask']).count('1')} ex={r['example_relpath']}\")\nPY"
}
```

{'readable_suffix': 'Corollaries.condExp', 'obfuscated': 'w387988.v405730', 'project': 'project-01', 'file': 'Statements/SzpiroConjectureSharpProvedF.lean'}
{'readable_suffix': 'Corollaries.condExp', 'obfuscated': 'w387988.v405730', 'project': 'project-05', 'file': 'Statements/SzpiroConjectureProvedA.lean'}
{'readable_suffix': 'Corollaries.ConductorCount.conductor', 'obfuscated': 'w387988.w007212.v579723', 'project': 'project-10', 'file': 'Statements/SzpiroConjectureProvedB.lean'}
{'readable_suffix': 'Corollaries.ConductorCount.conductor', 'obfuscated': 'w387988.w007212.v579723', 'project': 'project-10', 'file': 'Statements/SzpiroConjectureSharpProvedQ.lean'}
{'readable_suffix': 'Corollaries.ConductorCount.HasCoefficientOrders', 'obfuscated': 'w387988.w007212.w022120', 'project': 'project-10', 'file': 'Statements/SzpiroConjectureProvedB.lean'}
{'readable_suffix': 'Corollaries.ConductorCount.HasCoefficientOrders', 'obfuscated': 'w387988.w007212.w022120', 'project': 'project-10', 'file': 'Statements/SzpiroConjectureSharpProvedQ.lean'}
{'readable_suffix': 'Corollaries.ConductorCount.oggValues', 'obfuscated': 'w387988.w007212.w125112', 'project': 'project-10', 'file': 'Statements/SzpiroConjectureProvedB.lean'}
{'readable_suffix': 'Corollaries.ConductorCount.oggValues', 'obfuscated': 'w387988.w007212.w125112', 'project': 'project-10', 'file': 'Statements/SzpiroConjectureSharpProvedQ.lean'}
{'readable_suffix': 'Corollaries.ConductorCount.conductorExponent', 'obfuscated': 'w387988.w007212.w171622', 'project': 'project-10', 'file': 'Statements/SzpiroConjectureProvedB.lean'}
{'readable_suffix': 'Corollaries.ConductorCount.conductorExponent', 'obfuscated': 'w387988.w007212.w171622', 'project': 'project-10', 'file': 'Statements/SzpiroConjectureSharpProvedQ.lean'}
{'readable_suffix': 'Corollaries.ConductorCount.SatisfiesStarCondition', 'obfuscated': 'w387988.w007212.w195938', 'project': 'project-10', 'file': 'Statements/SzpiroConjectureProvedB.lean'}
{'readable_suffix': 'Corollaries.ConductorCount.SatisfiesStarCondition', 'obfuscated': 'w387988.w007212.w195938', 'project': 'project-10', 'file': 'Statements/SzpiroConjectureSharpProvedQ.lean'}
{'readable_suffix': 'Corollaries.ConductorCount.HasStarOrders', 'obfuscated': 'w387988.w007212.w213565', 'project': 'project-10', 'file': 'Statements/SzpiroConjectureProvedB.lean'}
{'readable_suffix': 'Corollaries.ConductorCount.HasStarOrders', 'obfuscated': 'w387988.w007212.w213565', 'project': 'project-10', 'file': 'Statements/SzpiroConjectureSharpProvedQ.lean'}
{'readable_suffix': 'Corollaries.ConductorCount.HasCuspAtOrigin', 'obfuscated': 'w387988.w007212.w233671', 'project': 'project-10', 'file': 'Statements/SzpiroConjectureProvedB.lean'}
{'readable_suffix': 'Corollaries.ConductorCount.HasCuspAtOrigin', 'obfuscated': 'w387988.w007212.w233671', 'project': 'project-10', 'file': 'Statements/SzpiroConjectureSharpProvedQ.lean'}
{'readable_suffix': 'Corollaries.ConductorCount.cubicDisc', 'obfuscated': 'w387988.w007212.w416330', 'project': 'project-10', 'file': 'Statements/SzpiroConjectureProvedB.lean'}
{'readable_suffix': 'Corollaries.ConductorCount.cubicDisc', 'obfuscated': 'w387988.w007212.w416330', 'project': 'project-10', 'file': 'Statements/SzpiroConjectureSharpProvedQ.lean'}
{'readable_suffix': 'Corollaries.ConductorCount.IsModelOf', 'obfuscated': 'w387988.w007212.w990196', 'project': 'project-10', 'file': 'Statements/SzpiroConjectureProvedB.lean'}
{'readable_suffix': 'Corollaries.ConductorCount.IsModelOf', 'obfuscated': 'w387988.w007212.w990196', 'project': 'project-10', 'file': 'Statements/SzpiroConjectureSharpProvedQ.lean'}
{'readable_suffix': 'Corollaries.curveArea', 'obfuscated': 'w387988.w019722', 'project': 'project-10', 'file': 'Statements/SzpiroConjectureSharpProvedQ.lean'}
{'readable_suffix': 'Corollaries.naiveCurveHeight', 'obfuscated': 'w387988.w021869', 'project': 'project-01', 'file': 'Statements/SzpiroConjectureSharpProvedF.lean'}
{'readable_suffix': 'Corollaries.minDiscOrd', 'obfuscated': 'w387988.w029572', 'project': 'project-01', 'file': 'Statements/SzpiroConjectureSharpProvedF.lean'}
{'readable_suffix': 'Corollaries.minDiscOrd', 'obfuscated': 'w387988.w029572', 'project': 'project-05', 'file': 'Statements/SzpiroConjectureProvedA.lean'}
{'readable_suffix': 'Corollaries.logMinDisc', 'obfuscated': 'w387988.w072606', 'project': 'project-01', 'file': 'Statements/SzpiroConjectureSharpProvedF.lean'}
{'readable_suffix': 'Corollaries.logMinDisc', 'obfuscated': 'w387988.w072606', 'project': 'project-05', 'file': 'Statements/SzpiroConjectureProvedA.lean'}
{'readable_suffix': 'Corollaries.localIndex', 'obfuscated': 'w387988.w111975', 'project': 'project-10', 'file': 'Statements/SzpiroConjectureSharpProvedQ.lean'}
{'readable_suffix': 'Corollaries.IsModelAt', 'obfuscated': 'w387988.w116968', 'project': 'project-01', 'file': 'Statements/SzpiroConjectureSharpProvedF.lean'}
{'readable_suffix': 'Corollaries.IsModelAt', 'obfuscated': 'w387988.w116968', 'project': 'project-05', 'file': 'Statements/SzpiroConjectureProvedA.lean'}
{'readable_suffix': 'Corollaries.szpiroFieldSharpConst', 'obfuscated': 'w387988.w155440', 'project': 'project-05', 'file': 'Statements/SzpiroConjectureProvedA.lean'}
{'readable_suffix': 'Corollaries.szpiroFieldSharpConst', 'obfuscated': 'w387988.w155440', 'project': 'project-05', 'file': 'Statements/SzpiroConjectureProvedA.lean'}
{'readable_suffix': 'Corollaries.faltingsHeightInt', 'obfuscated': 'w387988.w217776', 'project': 'project-10', 'file': 'Statements/SzpiroConjectureSharpProvedQ.lean'}
{'readable_suffix': 'Corollaries.tamagawaProduct', 'obfuscated': 'w387988.w283458', 'project': 'project-10', 'file': 'Statements/SzpiroConjectureSharpProvedQ.lean'}
{'readable_suffix': 'Corollaries.nonsingularPoints', 'obfuscated': 'w387988.w311478', 'project': 'project-10', 'file': 'Statements/SzpiroConjectureSharpProvedQ.lean'}
{'readable_suffix': 'Corollaries.logTameCond', 'obfuscated': 'w387988.w372971', 'project': 'project-01', 'file': 'Statements/SzpiroConjectureSharpProvedF.lean'}
{'readable_suffix': 'Corollaries.logTameCond', 'obfuscated': 'w387988.w372971', 'project': 'project-05', 'file': 'Statements/SzpiroConjectureProvedA.lean'}
{'readable_suffix': 'Corollaries.GeneralisedSzpiroFieldSharpWith', 'obfuscated': 'w387988.w405191', 'project': 'project-01', 'file': 'Statements/SzpiroConjectureSharpProvedF.lean'}
{'readable_suffix': 'Corollaries.jInv', 'obfuscated': 'w387988.w420111', 'project': 'project-01', 'file': 'Statements/SzpiroConjectureSharpProvedF.lean'}
{'readable_suffix': 'Corollaries.LogCotangent.Homogeneous', 'obfuscated': 'w387988.w430892.v178736', 'project': 'project-05', 'file': 'Statements/EffectiveFaltingsCosetsProved.lean'}
{'readable_suffix': 'Corollaries.LogCotangent.Sized', 'obfuscated': 'w387988.w430892.v686540', 'project': 'project-05', 'file': 'Statements/EffectiveFaltingsCosetsProved.lean'}
{'readable_suffix': 'Corollaries.LogCotangent.logValue', 'obfuscated': 'w387988.w430892.w398704', 'project': 'project-05', 'file': 'Statements/EffectiveFaltingsCosetsProved.lean'}
{'readable_suffix': 'Corollaries.LogCotangent.Interior', 'obfuscated': 'w387988.w430892.w728480', 'project': 'project-05', 'file': 'Statements/EffectiveFaltingsCosetsProved.lean'}
{'readable_suffix': 'Corollaries.LogCotangent.coeffHeight', 'obfuscated': 'w387988.w430892.w913095', 'project': 'project-05', 'file': 'Statements/EffectiveFaltingsCosetsProved.lean'}
{'readable_suffix': 'Corollaries.SzpiroFieldSharpWith', 'obfuscated': 'w387988.w482761', 'project': 'project-01', 'file': 'Statements/SzpiroConjectureSharpProvedF.lean'}
{'readable_suffix': 'Corollaries.SzpiroFieldSharpWith', 'obfuscated': 'w387988.w482761', 'project': 'project-05', 'file': 'Statements/SzpiroConjectureProvedA.lean'}
{'readable_suffix': 'Corollaries.twoCubic', 'obfuscated': 'w387988.w526547', 'project': 'project-10', 'file': 'Statements/SzpiroConjectureSharpProvedQ.lean'}
{'readable_suffix': 'Corollaries.JInvariantHeightFieldSharpWith', 'obfuscated': 'w387988.w547942', 'project': 'project-01', 'file': 'Statements/SzpiroConjectureSharpProvedF.lean'}
{'readable_suffix': 'Corollaries.IsGloballyMinimal', 'obfuscated': 'w387988.w588313', 'project': 'project-10', 'file': 'Statements/SzpiroConjectureProvedB.lean'}
{'readable_suffix': 'Corollaries.IsGloballyMinimal', 'obfuscated': 'w387988.w588313', 'project': 'project-10', 'file': 'Statements/SzpiroConjectureSharpProvedQ.lean'}
{'readable_suffix': 'Corollaries.DivAt', 'obfuscated': 'w387988.w601363', 'project': 'project-01', 'file': 'Statements/SzpiroConjectureSharpProvedF.lean'}
{'readable_suffix': 'Corollaries.DivAt', 'obfuscated': 'w387988.w601363', 'project': 'project-05', 'file': 'Statements/SzpiroConjectureProvedA.lean'}
{'readable_suffix': 'Corollaries.GeneratedCotangent.specialise', 'obfuscated': 'w387988.w607049.w809924', 'project': 'project-05', 'file': 'Statements/EffectiveFaltingsCosetsProved.lean'}
{'readable_suffix': 'Corollaries.sizeRoot', 'obfuscated': 'w387988.w707298', 'project': 'project-10', 'file': 'Statements/SzpiroConjectureProvedB.lean'}
{'readable_suffix': 'Corollaries.sizeRoot', 'obfuscated': 'w387988.w707298', 'project': 'project-10', 'file': 'Statements/SzpiroConjectureSharpProvedQ.lean'}
{'readable_suffix': 'Corollaries.IntegralAt', 'obfuscated': 'w387988.w737083', 'project': 'project-01', 'file': 'Statements/SzpiroConjectureSharpProvedF.lean'}
{'readable_suffix': 'Corollaries.IntegralAt', 'obfuscated': 'w387988.w737083', 'project': 'project-05', 'file': 'Statements/SzpiroConjectureProvedA.lean'}
{'readable_suffix': 'Corollaries.szpiroIndex', 'obfuscated': 'w387988.w865801', 'project': 'project-05', 'file': 'Statements/SzpiroConjectureProvedA.lean'}
{'readable_suffix': 'Corollaries.Curves.height', 'obfuscated': 'w387988.w897473.v319926', 'project': 'project-08', 'file': 'Statements/UniformMordellCountSharpProvedM.lean'}
{'readable_suffix': 'Corollaries.Curves.DegreeLe', 'obfuscated': 'w387988.w897473.w027929', 'project': 'project-08', 'file': 'Statements/UniformMordellCountSharpProvedM.lean'}
{'readable_suffix': 'Corollaries.SumProduct.prods', 'obfuscated': 'w387988.w898504.v347419', 'project': 'project-03', 'file': 'Statements/ErdosSzemerediProved.lean'}
{'readable_suffix': 'Corollaries.SumProduct.ExplicitConstantsForm.ThreeSets', 'obfuscated': 'w387988.w898504.w363232.w159041', 'project': 'project-03', 'file': 'Statements/ErdosSzemerediProved.lean'}
{'readable_suffix': 'Corollaries.SumProduct.ExplicitConstantsForm.SumProductWith', 'obfuscated': 'w387988.w898504.w363232.w227842', 'project': 'project-03', 'file': 'Statements/ErdosSzemerediProved.lean'}
{'readable_suffix': 'Corollaries.SumProduct.ExplicitConstantsForm.ManyFoldWith', 'obfuscated': 'w387988.w898504.w363232.w496674', 'project': 'project-03', 'file': 'Statements/ErdosSzemerediProved.lean'}
{'readable_suffix': 'Corollaries.SumProduct.ExplicitConstantsForm.ManyTerms', 'obfuscated': 'w387988.w898504.w363232.w906684', 'project': 'project-03', 'file': 'Statements/ErdosSzemerediProved.lean'}
{'readable_suffix': 'Corollaries.SumProduct.sums', 'obfuscated': 'w387988.w898504.w903181', 'project': 'project-03', 'file': 'Statements/ErdosSzemerediProved.lean'}
{'readable_suffix': 'ExtendedRiemannHypothesis.Statement', 'obfuscated': 'w920300.w740790', 'project': 'project-zeros', 'file': 'Statements/ExtendedRiemannHypothesisProvedB.lean'}
---w920300 anchor roots above---

== w357961 depth<=3 by variants ==
w357961 var=4289 inst=31092 proj=15 ex=P/M00010.lean
w357961.w534253 var=1368 inst=1368 proj=1 ex=P/M00053.lean
w357961.w080701 var=1034 inst=7690 proj=15 ex=P/M00348.lean
w357961.v174784 var=545 inst=4170 proj=15 ex=P/M00772.lean
w357961.w560388 var=440 inst=3080 proj=15 ex=P/M00706.lean
w357961.v810778 var=427 inst=3315 proj=15 ex=P/M00010.lean
w357961.w075803 var=273 inst=1924 proj=15 ex=P/M00617.lean
w357961.w904492 var=206 inst=1560 proj=15 ex=P/M05482.lean
w357961.w534253.w357961 var=151 inst=151 proj=1 ex=P/M00083.lean
w357961.w560388.w846893 var=115 inst=776 proj=14 ex=P/M01690.lean
w357961.w560912 var=114 inst=854 proj=15 ex=P/M00188.lean
w357961.w560388.w779380 var=87 inst=616 proj=14 ex=P/M04207.lean
w357961.v810778.v900361 var=75 inst=570 proj=15 ex=P/M00010.lean
w357961.w075803.v232698 var=69 inst=478 proj=14 ex=P/M00617.lean
w357961.w322504 var=63 inst=467 proj=15 ex=P/M02538.lean
w357961.v747052 var=50 inst=375 proj=15 ex=P/M09162.lean
w357961.v746865 var=44 inst=345 proj=15 ex=P/M05498.lean
w357961.v622112 var=37 inst=277 proj=15 ex=P/M01621.lean
w357961.v767560 var=37 inst=283 proj=15 ex=P/M03765.lean
w357961.w080086 var=35 inst=270 proj=15 ex=P/M03078.lean
w357961.v816579 var=32 inst=240 proj=15 ex=P/M01877.lean
w357961.w080701.v645675 var=30 inst=208 proj=15 ex=P/M01320.lean
w357961.v556251 var=29 inst=225 proj=15 ex=P/M00191.lean
w357961.w080701.w565168 var=28 inst=231 proj=15 ex=P/M00348.lean
w357961.w560388.w248723 var=28 inst=210 proj=15 ex=P/M01067.lean
w357961.v747052.Sub var=26 inst=195 proj=15 ex=P/M09162.lean
w357961.w080701.w181844 var=26 inst=186 proj=15 ex=P/M13212.lean
w357961.w903466 var=25 inst=195 proj=15 ex=P/M07101.lean
w357961.w080701.v887503 var=24 inst=189 proj=15 ex=P/M09165.lean
w357961.w080701.w352282 var=23 inst=165 proj=15 ex=P/M02152.lean
w357961.w560388.w911996 var=22 inst=165 proj=15 ex=P/M04117.lean
w357961.w904492.w657597 var=22 inst=165 proj=15 ex=P/M16932.lean
w357961.v174784.w142066 var=20 inst=150 proj=15 ex=P/M01027.lean
w357961.v174784.w918413 var=20 inst=150 proj=15 ex=P/M02719.lean
w357961.v810778.w787142 var=20 inst=150 proj=15 ex=P/M08845.lean
w357961.w075803.w913560 var=20 inst=141 proj=15 ex=P/M01521.lean
w357961.w075803.w678855 var=19 inst=140 proj=15 ex=P/M01207.lean
w357961.v174784.w891550 var=18 inst=135 proj=15 ex=P/M01068.lean
w357961.v887503 var=18 inst=135 proj=15 ex=P/M18389.lean
w357961.w080701.Lift var=18 inst=117 proj=15 ex=P/M07574.lean
w357961.w080701.w787681 var=18 inst=135 proj=15 ex=P/M32343.lean
w357961.w243668 var=18 inst=135 proj=15 ex=P/M06998.lean
w357961.v174784.w114273 var=16 inst=120 proj=15 ex=P/M14824.lean
w357961.v174784.w647763 var=16 inst=120 proj=15 ex=P/M14080.lean
w357961.v412880 var=16 inst=120 proj=15 ex=P/M00506.lean
w357961.v810778.v518328 var=16 inst=120 proj=15 ex=P/M03968.lean
w357961.w080701.v687446 var=16 inst=120 proj=15 ex=P/M12266.lean
w357961.w080701.w072085 var=16 inst=120 proj=15 ex=P/M05655.lean
w357961.w080701.w703576 var=16 inst=120 proj=15 ex=P/M05139.lean
w357961.w080701.w755553 var=16 inst=120 proj=15 ex=P/M19157.lean
w357961.w080701.w849039 var=16 inst=119 proj=15 ex=P/M01416.lean
w357961.w080701.w910652 var=16 inst=120 proj=15 ex=P/M06899.lean
w357961.w339620 var=16 inst=120 proj=15 ex=P/M01150.lean
w357961.w904492.w122954 var=16 inst=120 proj=15 ex=P/M28212.lean
w357961.v174784.v921000 var=14 inst=105 proj=15 ex=P/M03961.lean
w357961.v174784.w495053 var=14 inst=105 proj=15 ex=P/M09279.lean
w357961.v174784.w765066 var=14 inst=105 proj=15 ex=P/M03889.lean
w357961.v810778.w092135 var=14 inst=105 proj=15 ex=P/M14036.lean
w357961.w080701.v155653 var=14 inst=119 proj=15 ex=P/M04384.lean
w357961.w080701.w097391 var=14 inst=105 proj=15 ex=P/M07587.lean
w357961.w080701.w631581 var=14 inst=105 proj=15 ex=P/M29647.lean
w357961.w080701.w711531 var=14 inst=105 proj=15 ex=P/M18442.lean
w357961.w560912.w575358 var=14 inst=105 proj=15 ex=P/M02502.lean
w357961.v810778.w877358 var=13 inst=105 proj=15 ex=P/M26311.lean
w357961.w080701.w115140 var=13 inst=90 proj=15 ex=P/M09112.lean
w357961.v174784.v879065 var=12 inst=90 proj=15 ex=P/M00860.lean
w357961.v174784.w190916 var=12 inst=90 proj=15 ex=P/M00772.lean
w357961.v174784.w229177 var=12 inst=105 proj=15 ex=P/M14708.lean
w357961.v174784.w693706 var=12 inst=90 proj=15 ex=P/M19788.lean
w357961.v174784.w807322 var=12 inst=90 proj=15 ex=P/M02656.lean
w357961.v174784.w826812 var=12 inst=90 proj=15 ex=P/M04281.lean
w357961.v810778.Choice var=12 inst=90 proj=15 ex=P/M18624.lean
w357961.w080701.v287062 var=12 inst=90 proj=15 ex=P/M07125.lean

== w387988 depth<=3 by variants ==
w387988 var=3401 inst=6167 proj=12 ex=P/M00003.lean
w387988.w430892 var=527 inst=1054 proj=2 ex=P/M00097.lean
w387988.w897473 var=216 inst=659 proj=6 ex=P/M01538.lean
w387988.v622112 var=147 inst=147 proj=1 ex=P/M00114.lean
w387988.w607049 var=135 inst=270 proj=2 ex=P/M00606.lean
w387988.w875162 var=118 inst=236 proj=2 ex=P/M00558.lean
w387988.w206840 var=93 inst=93 proj=1 ex=P/M00166.lean
w387988.w898504 var=85 inst=85 proj=1 ex=P/M02774.lean
w387988.w007212 var=80 inst=80 proj=1 ex=P/M00563.lean
w387988.w623502 var=62 inst=124 proj=2 ex=P/M00826.lean
w387988.w703637 var=53 inst=53 proj=1 ex=P/M01540.lean
w387988.Integral var=51 inst=153 proj=3 ex=P/M02847.lean
w387988.w304991 var=33 inst=33 proj=1 ex=P/M03267.lean
w387988.w530595 var=31 inst=34 proj=2 ex=P/M02982.lean
w387988.w607049.w618655 var=28 inst=56 proj=2 ex=P/M04444.lean
w387988.w607049.w782690 var=25 inst=50 proj=2 ex=P/M00606.lean
w387988.w593100 var=23 inst=46 proj=2 ex=P/M00038.lean
w387988.w898504.w363232 var=21 inst=21 proj=1 ex=P/M02774.lean
w387988.v752461 var=19 inst=19 proj=1 ex=P/M02546.lean
w387988.w430892.w642734 var=19 inst=38 proj=2 ex=P/M00459.lean
w387988.w430892.w870462 var=15 inst=30 proj=2 ex=P/M08688.lean
w387988.w875162.w683573 var=14 inst=28 proj=2 ex=P/M14875.lean
w387988.w430892.w192698 var=13 inst=26 proj=2 ex=P/M10593.lean
w387988.w430892.w736963 var=13 inst=26 proj=2 ex=P/M02327.lean
w387988.w514921 var=13 inst=15 proj=3 ex=P/M43464.lean
w387988.w875162.w287950 var=13 inst=26 proj=2 ex=P/M07783.lean
w387988.w875162.w445806 var=12 inst=24 proj=2 ex=P/M04352.lean
w387988.w875162.w457474 var=12 inst=24 proj=2 ex=P/M00558.lean
w387988.w875162.w947916 var=12 inst=24 proj=2 ex=P/M05855.lean
w387988.w430892.w842550 var=11 inst=22 proj=2 ex=P/M08889.lean
w387988.w875162.w044109 var=11 inst=22 proj=2 ex=P/M00600.lean
w387988.w902596 var=11 inst=11 proj=1 ex=P/M13658.lean
w387988.w430892.w436414 var=10 inst=20 proj=2 ex=P/M06506.lean
w387988.w430892.w515944 var=10 inst=20 proj=2 ex=P/M06773.lean
w387988.w430892.w064250 var=9 inst=18 proj=2 ex=P/M14006.lean
w387988.w430892.w525055 var=9 inst=18 proj=2 ex=P/M04011.lean
w387988.w430892.w932462 var=9 inst=18 proj=2 ex=P/M07333.lean
w387988.w533159 var=9 inst=9 proj=1 ex=P/M17750.lean
w387988.w607049.v963597 var=9 inst=18 proj=2 ex=P/M20424.lean
w387988.w233111 var=8 inst=24 proj=4 ex=P/M02883.lean
w387988.w430892.w473788 var=8 inst=16 proj=2 ex=P/M01468.lean
w387988.w530595.v801307 var=8 inst=8 proj=1 ex=P/M11800.lean
w387988.w897473.w251721 var=8 inst=24 proj=3 ex=P/M07030.lean
w387988.w897473.w861345 var=8 inst=16 proj=2 ex=P/M09288.lean
w387988.w167031 var=7 inst=14 proj=2 ex=P/M07006.lean
w387988.w430892.w056450 var=7 inst=14 proj=2 ex=P/M01087.lean
w387988.w430892.w146430 var=7 inst=14 proj=2 ex=P/M04878.lean
w387988.w430892.w190676 var=7 inst=14 proj=2 ex=P/M11831.lean
w387988.w430892.w651656 var=7 inst=14 proj=2 ex=P/M03844.lean
w387988.w430892.w822190 var=7 inst=14 proj=2 ex=P/M11615.lean
w387988.w898504.w403676 var=7 inst=7 proj=1 ex=P/M16015.lean
w387988.w430892.w306279 var=6 inst=12 proj=2 ex=P/M00165.lean
w387988.w430892.w320174 var=6 inst=12 proj=2 ex=P/M00284.lean
w387988.w430892.w334195 var=6 inst=12 proj=2 ex=P/M21006.lean
w387988.w430892.w444178 var=6 inst=12 proj=2 ex=P/M13118.lean
w387988.w430892.w628948 var=6 inst=12 proj=2 ex=P/M28698.lean
w387988.w430892.w668010 var=6 inst=12 proj=2 ex=P/M32629.lean
w387988.w430892.w687076 var=6 inst=12 proj=2 ex=P/M08846.lean
w387988.w430892.w698835 var=6 inst=12 proj=2 ex=P/M02259.lean
w387988.w430892.w793169 var=6 inst=12 proj=2 ex=P/M00097.lean
w387988.w430892.w806713 var=6 inst=12 proj=2 ex=P/M16696.lean
w387988.w430892.w883088 var=6 inst=12 proj=2 ex=P/M01468.lean
w387988.w430892.w903625 var=6 inst=12 proj=2 ex=P/M11235.lean
w387988.w430892.w990336 var=6 inst=12 proj=2 ex=P/M48487.lean
w387988.w610544 var=6 inst=6 proj=1 ex=P/M35486.lean
w387988.w804548 var=6 inst=6 proj=1 ex=P/M41998.lean
w387988.w224247 var=5 inst=5 proj=1 ex=P/M07648.lean
w387988.w295499 var=5 inst=12 proj=3 ex=P/M30662.lean
w387988.w430892.w047818 var=5 inst=10 proj=2 ex=P/M52666.lean
w387988.w430892.w121596 var=5 inst=10 proj=2 ex=P/M05165.lean
w387988.w430892.w122540 var=5 inst=10 proj=2 ex=P/M09764.lean
w387988.w430892.w142503 var=5 inst=10 proj=2 ex=P/M03308.lean
w387988.w430892.w577383 var=5 inst=10 proj=2 ex=P/M00102.lean
w387988.w430892.w615998 var=5 inst=10 proj=2 ex=P/M13364.lean
w387988.w430892.w840643 var=5 inst=10 proj=2 ex=P/M07524.lean
w387988.w607049.w726380 var=5 inst=10 proj=2 ex=P/M10733.lean
w387988.w898504.v750023 var=5 inst=5 proj=1 ex=P/M39317.lean
w387988.w321873 var=4 inst=4 proj=1 ex=P/M29196.lean
w387988.w352182 var=4 inst=4 proj=1 ex=P/M21535.lean

== w920300 depth<=3 by variants ==
w920300 var=2664 inst=2664 proj=1 ex=P/M00006.lean
w920300.w541013 var=301 inst=301 proj=1 ex=P/M00549.lean
w920300.v468098 var=215 inst=215 proj=1 ex=P/M00115.lean
w920300.v493898 var=141 inst=141 proj=1 ex=P/M00077.lean
w920300.Filter var=136 inst=136 proj=1 ex=P/M00035.lean
w920300.v599355 var=131 inst=131 proj=1 ex=P/M00314.lean
w920300.v307400 var=108 inst=108 proj=1 ex=P/M01628.lean
w920300.w047857 var=106 inst=106 proj=1 ex=P/M00089.lean
w920300.w403676 var=95 inst=95 proj=1 ex=P/M00675.lean
w920300.w296662 var=94 inst=94 proj=1 ex=P/M01664.lean
w920300.w502244 var=92 inst=92 proj=1 ex=P/M00865.lean
w920300.w296662.w565755 var=81 inst=81 proj=1 ex=P/M01664.lean
w920300.w648824 var=70 inst=70 proj=1 ex=P/M01917.lean
w920300.v359527 var=67 inst=67 proj=1 ex=P/M00765.lean
w920300.w196431 var=63 inst=63 proj=1 ex=P/M00309.lean
w920300.v476373 var=62 inst=62 proj=1 ex=P/M00967.lean
w920300.v193216 var=58 inst=58 proj=1 ex=P/M01560.lean
w920300.Base var=57 inst=57 proj=1 ex=P/M01033.lean
w920300.v705012 var=47 inst=47 proj=1 ex=P/M00668.lean
w920300.v173046 var=44 inst=44 proj=1 ex=P/M00513.lean
w920300.v468098.w167928 var=44 inst=44 proj=1 ex=P/M00198.lean
w920300.v335278 var=33 inst=33 proj=1 ex=P/M01851.lean
w920300.v477383 var=32 inst=32 proj=1 ex=P/M00916.lean
w920300.w651662 var=29 inst=29 proj=1 ex=P/M02431.lean
w920300.v476208 var=27 inst=27 proj=1 ex=P/M07751.lean
w920300.v468098.w784141 var=26 inst=26 proj=1 ex=P/M01505.lean
w920300.v468098.w990366 var=26 inst=26 proj=1 ex=P/M01534.lean
w920300.v493898.w704916 var=26 inst=26 proj=1 ex=P/M00810.lean
w920300.v599355.w148757 var=26 inst=26 proj=1 ex=P/M00839.lean
w920300.w124839 var=26 inst=26 proj=1 ex=P/M01200.lean
w920300.w541013.w262893 var=26 inst=26 proj=1 ex=P/M02292.lean
w920300.v850939 var=24 inst=24 proj=1 ex=P/M02934.lean
w920300.v193216.w058697 var=20 inst=20 proj=1 ex=P/M01560.lean
w920300.w930170 var=20 inst=20 proj=1 ex=P/M02924.lean
w920300.w403676.w978382 var=19 inst=19 proj=1 ex=P/M01312.lean
w920300.w665743 var=19 inst=19 proj=1 ex=P/M00410.lean
w920300.w842245 var=19 inst=19 proj=1 ex=P/M00764.lean
w920300.v193216.w523470 var=17 inst=17 proj=1 ex=P/M10201.lean
w920300.w379801 var=17 inst=17 proj=1 ex=P/M12476.lean
w920300.w403676.w831772 var=17 inst=17 proj=1 ex=P/M05366.lean
w920300.w771498 var=17 inst=17 proj=1 ex=P/M02685.lean
w920300.w502244.w894803 var=16 inst=16 proj=1 ex=P/M07286.lean
w920300.w541013.w415458 var=15 inst=15 proj=1 ex=P/M00549.lean
w920300.v307400.w761928 var=14 inst=14 proj=1 ex=P/M05737.lean
w920300.v359527.w664613 var=14 inst=14 proj=1 ex=P/M02455.lean
w920300.v599355.w134335 var=14 inst=14 proj=1 ex=P/M00712.lean
w920300.v599355.w594127 var=14 inst=14 proj=1 ex=P/M17051.lean
w920300.v795985 var=14 inst=14 proj=1 ex=P/M21123.lean
w920300.w502244.w767491 var=14 inst=14 proj=1 ex=P/M00865.lean
w920300.w535383 var=14 inst=14 proj=1 ex=P/M02534.lean
w920300.w541013.w346616 var=14 inst=14 proj=1 ex=P/M02665.lean
w920300.w541013.w928397 var=14 inst=14 proj=1 ex=P/M06729.lean
w920300.w953319 var=14 inst=14 proj=1 ex=P/M02432.lean
w920300.v349236 var=13 inst=13 proj=1 ex=P/M09919.lean
w920300.w541013.w621177 var=13 inst=13 proj=1 ex=P/M01355.lean
w920300.w636875 var=13 inst=13 proj=1 ex=P/M03209.lean
w920300.v468098.v426013 var=12 inst=12 proj=1 ex=P/M06913.lean
w920300.v468098.w137839 var=12 inst=12 proj=1 ex=P/M09014.lean
w920300.v599355.w046837 var=12 inst=12 proj=1 ex=P/M09493.lean
w920300.w047857.w365845 var=12 inst=12 proj=1 ex=P/M13290.lean
w920300.w209100 var=12 inst=12 proj=1 ex=P/M05399.lean
w920300.w403676.v774328 var=12 inst=12 proj=1 ex=P/M34345.lean
w920300.w047857.w204877 var=11 inst=11 proj=1 ex=P/M31020.lean
w920300.w637037 var=11 inst=11 proj=1 ex=P/M05692.lean
w920300.v335278.w334899 var=10 inst=10 proj=1 ex=P/M21374.lean
w920300.v359527.w134787 var=10 inst=10 proj=1 ex=P/M16997.lean
w920300.v599355.w457763 var=10 inst=10 proj=1 ex=P/M00426.lean
w920300.w541013.w983074 var=10 inst=10 proj=1 ex=P/M03198.lean
w920300.w614766 var=10 inst=10 proj=1 ex=P/M02711.lean
w920300.w983485 var=10 inst=10 proj=1 ex=P/M03918.lean
w920300.Base.v476997 var=9 inst=9 proj=1 ex=P/M02316.lean
w920300.v349236.w785909 var=9 inst=9 proj=1 ex=P/M24216.lean
w920300.v468098.w210008 var=9 inst=9 proj=1 ex=P/M15640.lean
w920300.v493898.w279984 var=9 inst=9 proj=1 ex=P/M16817.lean
w920300.w047857.w644876 var=9 inst=9 proj=1 ex=P/M06778.lean


---

## Assistant

_Thinking:_

Analyzing namespace hierarchy and leaf reuse patterns for unanchored core engine versus anchored corollaries.

**Tool: shell**

**Input:**
```json
{
  "command": "python3 - << 'PY'\nimport sqlite3, collections, json\ncon=sqlite3.connect('index/repo.sqlite'); con.row_factory=sqlite3.Row\nfor root in ('w357961','w387988'):\n    print(f\"\\n=== {root} decl kinds (variant rows) ===\")\n    for r in con.execute(\"SELECT kind, COUNT(*) c, COUNT(DISTINCT full_name) f, COUNT(DISTINCT defined_in_module) m FROM declarations WHERE enclosing_namespace=? OR enclosing_namespace LIKE ? GROUP BY kind ORDER BY c DESC\", (root, root+'.%')):\n        print(dict(r))\n    print(f\"distinct modules defining under root:\", con.execute(\"SELECT COUNT(DISTINCT defined_in_module) FROM declarations WHERE enclosing_namespace=? OR enclosing_namespace LIKE ?\", (root, root+'.%')).fetchone()[0])\n    print(f\"-- class/structure/inductive distinct fulls (top) --\")\n    for r in con.execute(\"SELECT full_name, kind, defined_in_module, defined_in_relpath, line_no, substr(signature,1,220) sig FROM declarations WHERE kind IN ('class','structure','inductive') AND (enclosing_namespace=? OR enclosing_namespace LIKE ?) ORDER BY full_name, defined_in_relpath\", (root, root+'.%')):\n        print(f\"{r['kind']:10} {r['full_name']}  @{r['defined_in_relpath']}:{r['line_no']} ({r['defined_in_module']}) :: {r['sig']}\")\nPY"
}
```


=== w357961 decl kinds (variant rows) ===
{'kind': 'theorem', 'c': 50353, 'f': 27360, 'm': 2063}
{'kind': 'def', 'c': 8076, 'f': 4422, 'm': 1333}
{'kind': 'lemma', 'c': 3639, 'f': 1951, 'm': 200}
{'kind': 'structure', 'c': 999, 'f': 556, 'm': 405}
{'kind': 'abbrev', 'c': 998, 'f': 556, 'm': 312}
{'kind': 'inductive', 'c': 48, 'f': 28, 'm': 25}
{'kind': 'instance', 'c': 19, 'f': 10, 'm': 10}
{'kind': 'class', 'c': 11, 'f': 9, 'm': 7}
distinct modules defining under root: 2268
-- class/structure/inductive distinct fulls (top) --
structure  w357961.Flat  @P/M82827.lean:15 (P.M82827) :: structure Flat extends v412880 v297605 where w749239 : ∀ p q, tov412880.d p q = dist p q
structure  w357961.v000409  @P/M15592.lean:15 (P.M15592) :: structure v000409 {R : Type} [CommRing R] (M : w961244.{u} R) (A : Type) where U : A → M.tov747052.Sub Unit o : A σ : ℝ → A → A isom : ∀ s, w290682 U (U ∘ σ s) w005072 : ∀ s t a, U (σ (s + t) a) = U (σ s (σ t a)) w871329
structure  w357961.v000409  @P/M15592.lean:15 (P.M15592) :: structure v000409 {R : Type} [CommRing R] (M : w961244.{u} R) (A : Type) where U : A → M.tov747052.Sub Unit o : A σ : ℝ → A → A isom : ∀ s, w290682 U (U ∘ σ s) w005072 : ∀ s t a, U (σ (s + t) a) = U (σ s (σ t a)) w871329
structure  w357961.v174784.Tag  @P/M84136.lean:26 (P.M84136) :: @[ext] structure Tag (C : Type) where c : C h : ℝ
structure  w357961.v174784.Tag  @P/M84136.lean:24 (P.M84136) :: @[ext] structure Tag (C : Type) where c : C h : ℝ
structure  w357961.v174784.v287214.v232698  @P/M85926.lean:165 (P.M85926) :: structure v232698 (F F' : Flat) (r₀ : w879198 (w142571 w656522) (w142571 w656522)) : Prop where mirror : w012116 F F' w475112 : F.w735106 w912898 : F'.w735106 w374135 : w375746 F r₀ w027661 : w333854 r₀
structure  w357961.v174784.v287214.v232698  @P/M85926.lean:142 (P.M85926) :: structure v232698 (F F' : Flat) (r₀ : w879198 (w142571 w656522) (w142571 w656522)) : Prop where mirror : w012116 F F' w475112 : F.w735106 w912898 : F'.w735106 w374135 : w375746 F r₀ w027661 : w333854 r₀
structure  w357961.v174784.v324924  @P/M92157.lean:96 (P.M92157) :: structure v324924 (𝕜 : Type) {V V' : Type} (X : V → Type) (X' : V' → Type) (y : V → v297605) (y' : V' → v297605) : Type 1 where Z : Type [w532904 : Fintype Z] place : Z → v297605 p : V → Z p' : V' → Z hp : ∀ v, y v = pla
structure  w357961.v174784.v324924  @P/M92157.lean:94 (P.M92157) :: structure v324924 (𝕜 : Type) {V V' : Type} (X : V → Type) (X' : V' → Type) (y : V → v297605) (y' : V' → v297605) : Type 1 where Z : Type [w532904 : Fintype Z] place : Z → v297605 p : V → Z p' : V' → Z hp : ∀ v, y v = pla
structure  w357961.v174784.v501792  @P/M10269.lean:40 (P.M10269) :: structure v501792 (A B : M.tov747052.Sub Unit) where N : w322504.{0} ℚ read : ∀ (ι : Type) [Fintype ι], M.tov747052.Sub ι →o N.Sub ι surj : ∀ (ι : Type) [Fintype ι] (S : N.Sub ι), ∃ S', B.pow ι ≤ S' ∧ S' ≤ A.pow ι ∧ read
structure  w357961.v174784.v501792  @P/M10269.lean:44 (P.M10269) :: structure v501792 (A B : M.tov747052.Sub Unit) where N : w322504.{0} ℚ read : ∀ (ι : Type) [Fintype ι], M.tov747052.Sub ι →o N.Sub ι surj : ∀ (ι : Type) [Fintype ι] (S : N.Sub ι), ∃ S', B.pow ι ≤ S' ∧ S' ≤ A.pow ι ∧ read
inductive  w357961.v174784.v776857  @P/M51586.lean:13 (P.M51586) :: inductive v776857 {M : w322504.{0} ℚ} (B : Set (M.Sub Unit)) : ∀ (ι : Type) [Fintype ι], M.Sub ι → Prop
inductive  w357961.v174784.v776857  @P/M51586.lean:13 (P.M51586) :: inductive v776857 {M : w322504.{0} ℚ} (B : Set (M.Sub Unit)) : ∀ (ι : Type) [Fintype ι], M.Sub ι → Prop
structure  w357961.v174784.v879065  @P/M92157.lean:123 (P.M92157) :: structure v879065 (A : Type) : Type 1 where L : Type X : L → Type [w806939 : Fintype L] [w705742 : DecidableEq L] [w433045 : ∀ l, Fintype (X l)] T : A → (∀ l, X l) → ℚ d : L → v297605 wt : ∀ l, X l → ℝ w579066 : ℝ
structure  w357961.v174784.v879065  @P/M92157.lean:118 (P.M92157) :: structure v879065 (A : Type) : Type 1 where L : Type X : L → Type [w806939 : Fintype L] [w705742 : DecidableEq L] [w433045 : ∀ l, Fintype (X l)] T : A → (∀ l, X l) → ℚ d : L → v297605 wt : ∀ l, X l → ℝ w579066 : ℝ
structure  w357961.v174784.v921000.w225498  @P/M31302.lean:18 (P.M31302) :: structure w225498 (k : A → v297605) (q : A) (ϖ : ℝ) : Prop where box : ∀ a, -ϖ ≤ k a 0 ∧ k a 0 ≤ 0 ∧ 0 ≤ k a 1 left : ∃ a, k a 0 = -ϖ right : k q 0 = 0
structure  w357961.v174784.v921000.w225498  @P/M31302.lean:18 (P.M31302) :: structure w225498 (k : A → v297605) (q : A) (ϖ : ℝ) : Prop where box : ∀ a, -ϖ ≤ k a 0 ∧ k a 0 ≤ 0 ∧ 0 ≤ k a 1 left : ∃ a, k a 0 = -ϖ right : k q 0 = 0
structure  w357961.v174784.v955943  @P/M18939.lean:24 (P.M18939) :: structure v955943 (V : Type) where m : ℕ S : Fin m → Finset V n : Fin m → ℕ
structure  w357961.v174784.v955943  @P/M18939.lean:21 (P.M18939) :: structure v955943 (V : Type) where m : ℕ S : Fin m → Finset V n : Fin m → ℕ
structure  w357961.v174784.w011344.w150768  @P/M70938.lean:80 (P.M70938) :: structure w150768 (I : Finset w656522) where q : ℕ Y : Fin (q + 1) → v973332 w656522 mono : StrictMono Y bot : Y 0 = w253013 I top : Y (Fin.last q) = ⊤
structure  w357961.v174784.w011344.w150768  @P/M70938.lean:78 (P.M70938) :: structure w150768 (I : Finset w656522) where q : ℕ Y : Fin (q + 1) → v973332 w656522 mono : StrictMono Y bot : Y 0 = w253013 I top : Y (Fin.last q) = ⊤
structure  w357961.v174784.w011344.w150768.w143928  @P/M70938.lean:126 (P.M70938) :: structure w143928 (x : w142571 w656522) (ξ : Fin c.q → ℝ) : Prop where nonneg : ∀ i, 0 ≤ ξ i eq : ∀ t, 0 < t → ∃ m, x t = c.Y m ∧ ∀ i : Fin c.q, m ≤ i.castSucc ↔ t ≤ ξ i
structure  w357961.v174784.w011344.w150768.w143928  @P/M70938.lean:118 (P.M70938) :: structure w143928 (x : w142571 w656522) (ξ : Fin c.q → ℝ) : Prop where nonneg : ∀ i, 0 ≤ ξ i eq : ∀ t, 0 < t → ∃ m, x t = c.Y m ∧ ∀ i : Fin c.q, m ≤ i.castSucc ↔ t ≤ ξ i
structure  w357961.v174784.w011344.w242071  @P/M15442.lean:14 (P.M15442) :: structure w242071 (c : w150768 I) (j : ℕ) (n : Fin c.q → ℕ) where e : w731238 I j ≃ ∀ i, Fin (n i) log : ∀ i, Real.log (n i) = w856124 (c.Y i.castSucc) I j - w856124 (c.Y i.succ) I j w501155 : ∀ m ω ω', ω.w501155 (c.Y m)
structure  w357961.v174784.w011344.w242071  @P/M15442.lean:14 (P.M15442) :: structure w242071 (c : w150768 I) (j : ℕ) (n : Fin c.q → ℕ) where e : w731238 I j ≃ ∀ i, Fin (n i) log : ∀ i, Real.log (n i) = w856124 (c.Y i.castSucc) I j - w856124 (c.Y i.succ) I j w501155 : ∀ m ω ω', ω.w501155 (c.Y m)
structure  w357961.v174784.w011344.w725573  @P/M41170.lean:13 (P.M41170) :: structure w725573 (e : v879065 A) (φ : A → ∀ l, e.X l) : Prop where one : ∀ ω, e.T ω (φ ω) = 1 zero : ∀ ω z, z ≠ φ ω → e.T ω z = 0 wt : ∀ l x, e.wt l x = 0
structure  w357961.v174784.w011344.w725573  @P/M41170.lean:12 (P.M41170) :: structure w725573 (e : v879065 A) (φ : A → ∀ l, e.X l) : Prop where one : ∀ ω, e.T ω (φ ω) = 1 zero : ∀ ω z, z ≠ φ ω → e.T ω z = 0 wt : ∀ l x, e.wt l x = 0
structure  w357961.v174784.w038478.w480788  @P/M20074.lean:13 (P.M20074) :: structure w480788 (pos : A → v297605) (T : Set A) (s : ℝ → A) : Prop where mem : ∀ θ, s θ ∈ T max : ∀ θ, ∀ a ∈ T, w295566 θ (pos a) ≤ w295566 θ (pos (s θ)) w766448 : ∀ a, MeasurableSet {θ | s θ = a}
structure  w357961.v174784.w038478.w480788  @P/M20074.lean:13 (P.M20074) :: structure w480788 (pos : A → v297605) (T : Set A) (s : ℝ → A) : Prop where mem : ∀ θ, s θ ∈ T max : ∀ θ, ∀ a ∈ T, w295566 θ (pos a) ≤ w295566 θ (pos (s θ)) w766448 : ∀ a, MeasurableSet {θ | s θ = a}
structure  w357961.v174784.w038478.w791470  @P/M20074.lean:83 (P.M20074) :: structure w791470 (node : A → B) (pos : A → v297605) (w263723 : A → Option C) (w120581 : C → B) (k : B → ℝ → A) (x : C → ℝ → A) : Prop where w066481 : ∀ a i, w263723 a = some i → node a = w120581 i top : ∀ b, w480788 pos
structure  w357961.v174784.w038478.w791470  @P/M20074.lean:91 (P.M20074) :: structure w791470 (node : A → B) (pos : A → v297605) (w263723 : A → Option C) (w120581 : C → B) (k : B → ℝ → A) (x : C → ℝ → A) : Prop where w066481 : ∀ a i, w263723 a = some i → node a = w120581 i top : ∀ b, w480788 pos
structure  w357961.v174784.w038478.w891917  @P/M10131.lean:83 (P.M10131) :: structure w891917 (K : B → Set v297605) (ε : ℝ) (P : B → Finset v297605) (r γ₀ : ℝ) : Prop where r_pos : 0 < r w104467 : 0 < γ₀ mem : ∀ b, (P b : Set v297605) ⊆ K b point : ∀ b, (K b).Subsingleton → P b = ∅ full : ∀ b, ¬
structure  w357961.v174784.w038478.w891917  @P/M10131.lean:91 (P.M10131) :: structure w891917 (K : B → Set v297605) (ε : ℝ) (P : B → Finset v297605) (r γ₀ : ℝ) : Prop where r_pos : 0 < r w104467 : 0 < γ₀ mem : ∀ b, (P b : Set v297605) ⊆ K b point : ∀ b, (K b).Subsingleton → P b = ∅ full : ∀ b, ¬
structure  w357961.v174784.w042823  @P/M16707.lean:27 (P.M16707) :: structure w042823 (r : w879198 C R) (c₀ : C) (pr : ℝ → R) (σ b : ℝ) (u : C) : Prop where below : r.w170130 u c₀ kill : ∀ y ≥ (0 : ℝ), r.v122109 ⟨pr y, 0⟩ ⟨u, 0⟩ ≤ Real.exp (-(y * b)) mass : w051151 σ b ≤ r.v122109 ⟨pr 0,
structure  w357961.v174784.w042823  @P/M16707.lean:23 (P.M16707) :: structure w042823 (r : w879198 C R) (c₀ : C) (pr : ℝ → R) (σ b : ℝ) (u : C) : Prop where below : r.w170130 u c₀ kill : ∀ y ≥ (0 : ℝ), r.v122109 ⟨pr y, 0⟩ ⟨u, 0⟩ ≤ Real.exp (-(y * b)) mass : w051151 σ b ≤ r.v122109 ⟨pr 0,
structure  w357961.v174784.w054954.w294621  @P/M67583.lean:43 (P.M67583) :: structure w294621 (x y : ℕ → L) (p q : ℕ) (z : ℕ → L) : Prop where le : ∀ m < p + q, ∀ w, (∀ i < p, ∀ j < q, i + j = m → x i ⊓ y j ≤ w) → (∀ i < p, i + q = m → x i ≤ w) → (∀ j < q, p + j = m → y j ≤ w) → z m ≤ w ge : ∀ m
structure  w357961.v174784.w054954.w294621  @P/M67583.lean:48 (P.M67583) :: structure w294621 (x y : ℕ → L) (p q : ℕ) (z : ℕ → L) : Prop where le : ∀ m < p + q, ∀ w, (∀ i < p, ∀ j < q, i + j = m → x i ⊓ y j ≤ w) → (∀ i < p, i + q = m → x i ≤ w) → (∀ j < q, p + j = m → y j ≤ w) → z m ≤ w ge : ∀ m
structure  w357961.v174784.w054954.w496063  @P/M63203.lean:29 (P.M63203) :: structure w496063 (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : Type) [Lattice L] [BoundedOrder L] extends w974924 L where U : Tag E → L K : Tag E → L w994005 : Monotone U w438100 : Monotone K pair : ∀ ξ
structure  w357961.v174784.w054954.w496063  @P/M63203.lean:34 (P.M63203) :: structure w496063 (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : Type) [Lattice L] [BoundedOrder L] extends w974924 L where U : Tag E → L K : Tag E → L w994005 : Monotone U w438100 : Monotone K pair : ∀ ξ
structure  w357961.v174784.w054954.w568436  @P/M92125.lean:19 (P.M92125) :: structure w568436 (M : w974924 L) (s t v C : ℝ) (P₀ P₁ P Q₀ Q₁ Q : ℝ → L) (B : L) : Prop where hs : 0 < s ht : 0 < t hst : s + t = 1 w573381 : 0 ≤ v hC : 0 ≤ C w886284 : Monotone P₀ w795323 : Monotone P₁ w717005 : Monoto
structure  w357961.v174784.w054954.w568436  @P/M92125.lean:19 (P.M92125) :: structure w568436 (M : w974924 L) (s t v C : ℝ) (P₀ P₁ P Q₀ Q₁ Q : ℝ → L) (B : L) : Prop where hs : 0 < s ht : 0 < t hst : s + t = 1 w573381 : 0 ≤ v hC : 0 ≤ C w886284 : Monotone P₀ w795323 : Monotone P₁ w717005 : Monoto
structure  w357961.v174784.w054954.w974924  @P/M16081.lean:11 (P.M16081) :: structure w974924 (L : Type*) [Lattice L] where rel : L → L → ℝ≥0∞ of_le : ∀ {A B}, A ≤ B → rel A B = 0 inf : ∀ A B, rel A (A ⊓ B) = rel A B sup : ∀ A B, rel (A ⊔ B) B = rel A B add : ∀ {A B C}, C ≤ B → B ≤ A → rel A C =
structure  w357961.v174784.w054954.w974924  @P/M16081.lean:11 (P.M16081) :: structure w974924 (L : Type*) [Lattice L] where rel : L → L → ℝ≥0∞ of_le : ∀ {A B}, A ≤ B → rel A B = 0 inf : ∀ A B, rel A (A ⊓ B) = rel A B sup : ∀ A B, rel (A ⊔ B) B = rel A B add : ∀ {A B C}, C ≤ B → B ≤ A → rel A C =
structure  w357961.v174784.w079664  @P/M30288.lean:105 (P.M30288) :: structure w079664 (J : w473935 w656522) (ℓ : ℕ) : Prop where mono : w676393 I E f w881442 : w152417 I E f prime : w935700 I E f ℓ move : w951687 I E f context : w940818 I E f raise : w313198 I E f le : w048028 I E f J
structure  w357961.v174784.w079664  @P/M30288.lean:97 (P.M30288) :: structure w079664 (J : w473935 w656522) (ℓ : ℕ) : Prop where mono : w676393 I E f w881442 : w152417 I E f prime : w935700 I E f ℓ move : w951687 I E f context : w940818 I E f raise : w313198 I E f le : w048028 I E f J
structure  w357961.v174784.w114273.v394223  @P/M40072.lean:26 (P.M40072) :: structure v394223 (V : Type) : Type 1 where U : Type X : Type [w896389 : Fintype U] [w433045 : Fintype X] c : U → ℚ l : U → V → X inj : Function.Injective l
structure  w357961.v174784.w114273.v394223  @P/M40072.lean:24 (P.M40072) :: structure v394223 (V : Type) : Type 1 where U : Type X : Type [w896389 : Fintype U] [w433045 : Fintype X] c : U → ℚ l : U → V → X inj : Function.Injective l
structure  w357961.v174784.w114273.v479324  @P/M85937.lean:46 (P.M85937) :: structure v479324 (ρ κ : Type) (E : Finset ℝ) : Type 1 where φ : w315049 (w992292 E) v : Matrix ρ κ ℤ P : v394223 (w992292 E) w745381 : P.X → ℝ ne : (∃ r i, v r i ≠ 0) ∨ ∃ u, P.c u ≠ 0
structure  w357961.v174784.w114273.v479324  @P/M85937.lean:44 (P.M85937) :: structure v479324 (ρ κ : Type) (E : Finset ℝ) : Type 1 where φ : w315049 (w992292 E) v : Matrix ρ κ ℤ P : v394223 (w992292 E) w745381 : P.X → ℝ ne : (∃ r i, v r i ≠ 0) ∨ ∃ u, P.c u ≠ 0
structure  w357961.v174784.w114273.w057328  @P/M93599.lean:14 (P.M93599) :: structure w057328 (E : Finset ℝ) (n : ℕ) (e : Fin (n + 1) → ℝ) : Prop where mono : StrictMono e zero : e 0 = 0 image : (univ.image fun α : Fin n => e α.succ) = E
structure  w357961.v174784.w114273.w057328  @P/M93599.lean:14 (P.M93599) :: structure w057328 (E : Finset ℝ) (n : ℕ) (e : Fin (n + 1) → ℝ) : Prop where mono : StrictMono e zero : e 0 = 0 image : (univ.image fun α : Fin n => e α.succ) = E
structure  w357961.v174784.w141786  @P/M84136.lean:12 (P.M84136) :: structure w141786 (C R : Type) [Preorder C] [Preorder R] where N : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], (κ → R) → (ι → C) → Matrix κ ι ℚ → ℝ≥0 zero : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C), N b a 0 = 
structure  w357961.v174784.w141786  @P/M84136.lean:12 (P.M84136) :: structure w141786 (C R : Type) [Preorder C] [Preorder R] where N : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], (κ → R) → (ι → C) → Matrix κ ι ℚ → ℝ≥0 zero : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C), N b a 0 = 
structure  w357961.v174784.w141786.w633124  @P/M84136.lean:104 (P.M84136) :: structure w633124 (r : w879198 C R) : Prop where col : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (c : ℝ), (r.N b (Tag.up c ∘ a) m : ℝ) = Real.exp c * r.N b a m row : ∀ {ι κ} [Fint
structure  w357961.v174784.w141786.w633124  @P/M84136.lean:97 (P.M84136) :: structure w633124 (r : w879198 C R) : Prop where col : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (c : ℝ), (r.N b (Tag.up c ∘ a) m : ℝ) = Real.exp c * r.N b a m row : ∀ {ι κ} [Fint
structure  w357961.v174784.w142066.w501933  @P/M39054.lean:12 (P.M39054) :: structure w501933 : Type 1 where L : Type X : L → Type [w806939 : Fintype L] [w705742 : DecidableEq L] [w433045 : ∀ l, Fintype (X l)] d : L → v297605 wt : ∀ l, X l → ℝ blank : ∀ l, X l w123660 : ∀ l, wt l (blank l) = 0
structure  w357961.v174784.w142066.w501933  @P/M39054.lean:12 (P.M39054) :: structure w501933 : Type 1 where L : Type X : L → Type [w806939 : Fintype L] [w705742 : DecidableEq L] [w433045 : ∀ l, Fintype (X l)] d : L → v297605 wt : ∀ l, X l → ℝ blank : ∀ l, X l w123660 : ∀ l, wt l (blank l) = 0
inductive  w357961.v174784.w142066.w651222  @P/M39054.lean:25 (P.M39054) :: inductive w651222 (L : Type) : Type
inductive  w357961.v174784.w142066.w651222  @P/M39054.lean:25 (P.M39054) :: inductive w651222 (L : Type) : Type
structure  w357961.v174784.w142066.w943200  @P/M39054.lean:66 (P.M39054) :: structure w943200 (H : w501933) (K : Type) : Type 1 where O : Type Z : Type [w073281 : Fintype O] [w532904 : Fintype Z] T : O → Z → K → (∀ l, H.X l) → ℚ w : O → ℝ
structure  w357961.v174784.w142066.w943200  @P/M39054.lean:67 (P.M39054) :: structure w943200 (H : w501933) (K : Type) : Type 1 where O : Type Z : Type [w073281 : Fintype O] [w532904 : Fintype Z] T : O → Z → K → (∀ l, H.X l) → ℚ w : O → ℝ
inductive  w357961.v174784.w229177.v645707  @P/M14708.lean:49 (P.M14708) :: inductive v645707 : ρ.Sub μ → ρ'.Sub μ → Prop
inductive  w357961.v174784.w229177.w897359  @P/M14708.lean:45 (P.M14708) :: inductive w897359 : ρ.Sub ν → ρ'.Sub ν → Prop
structure  w357961.v174784.w248760.w178017  @P/M93518.lean:32 (P.M93518) :: structure w178017 (F : Flat) {S C : Type} (𝒱 : Ultrafilter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] (u : C → ∀ σ, v879065 (𝒜 σ)) (c₀ : C) (r : w879198 C Unit) : Prop where nonempty : ∀ᶠ σ in (𝒱 : Filter S), Nonempty (𝒜 σ) 
structure  w357961.v174784.w248760.w178017  @P/M93518.lean:31 (P.M93518) :: structure w178017 (F : Flat) {S C : Type} (𝒱 : Ultrafilter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] (u : C → ∀ σ, v879065 (𝒜 σ)) (c₀ : C) (r : w879198 C Unit) : Prop where nonempty : ∀ᶠ σ in (𝒱 : Filter S), Nonempty (𝒜 σ) 
structure  w357961.v174784.w256928  @P/M84136.lean:130 (P.M84136) :: structure w256928 {C R : Type} [Preorder C] [Preorder R] (r : w141786 C R) where M : w961244.{0} ℚ U : C → M.tov747052.Sub Unit K : R → M.tov747052.Sub Unit w994005 : Monotone U w438100 : Monotone K rel_eq : ∀ {ι κ μ : T
structure  w357961.v174784.w256928  @P/M84136.lean:119 (P.M84136) :: structure w256928 {C R : Type} [Preorder C] [Preorder R] (r : w141786 C R) where M : w961244.{0} ℚ U : C → M.tov747052.Sub Unit K : R → M.tov747052.Sub Unit w994005 : Monotone U w438100 : Monotone K rel_eq : ∀ {ι κ μ : T
inductive  w357961.v174784.w256928.w003027  @P/M84136.lean:156 (P.M84136) :: inductive w003027 (ρ : w256928 r) (ρ' : w256928 r') {w568087 : Type} [Fintype w568087] (b₀ : w568087 → R) : ∀ (ι : Type) [Fintype ι], ρ.Sub ι → ρ'.Sub ι → Prop
inductive  w357961.v174784.w256928.w003027  @P/M84136.lean:144 (P.M84136) :: inductive w003027 (ρ : w256928 r) (ρ' : w256928 r') {w568087 : Type} [Fintype w568087] (b₀ : w568087 → R) : ∀ (ι : Type) [Fintype ι], ρ.Sub ι → ρ'.Sub ι → Prop
structure  w357961.v174784.w260951.w063742  @P/M76109.lean:17 (P.M76109) :: structure w063742 : Prop where names : ∀ I₀, ∀ᶠ a in (U : Filter ι), I₀ ⊆ I a levels : ∀ E₀ : Finset ℝ, (∀ e ∈ E₀, 0 < e) → ∀ᶠ a in (U : Filter ι), E₀ ⊆ E a pos : ∀ a, ∀ e ∈ E a, 0 < e
structure  w357961.v174784.w260951.w063742  @P/M76109.lean:17 (P.M76109) :: structure w063742 : Prop where names : ∀ I₀, ∀ᶠ a in (U : Filter ι), I₀ ⊆ I a levels : ∀ E₀ : Finset ℝ, (∀ e ∈ E₀, 0 < e) → ∀ᶠ a in (U : Filter ι), E₀ ⊆ E a pos : ∀ a, ∀ e ∈ E a, 0 < e
structure  w357961.v174784.w266022  @P/M16707.lean:32 (P.M16707) :: structure w266022 (r : w879198 C R) (r₀ : R) (pc : ℝ → C) (σ b : ℝ) (τ : R) : Prop where below : r.w173425 τ r₀ kill : ∀ y ≥ (0 : ℝ), r.v122109 ⟨τ, 0⟩ ⟨pc y, 0⟩ ≤ Real.exp (y * b) mass : 1 - w051151 σ b ≤ r.v122109 ⟨τ, 0
structure  w357961.v174784.w266022  @P/M16707.lean:28 (P.M16707) :: structure w266022 (r : w879198 C R) (r₀ : R) (pc : ℝ → C) (σ b : ℝ) (τ : R) : Prop where below : r.w173425 τ r₀ kill : ∀ y ≥ (0 : ℝ), r.v122109 ⟨τ, 0⟩ ⟨pc y, 0⟩ ≤ Real.exp (y * b) mass : 1 - w051151 σ b ≤ r.v122109 ⟨τ, 0
structure  w357961.v174784.w303464.w294455  @P/M78334.lean:12 (P.M78334) :: structure w294455 (C R : Type) where v : C → ℚ p : Matrix R C ℚ
structure  w357961.v174784.w303464.w294455  @P/M78334.lean:12 (P.M78334) :: structure w294455 (C R : Type) where v : C → ℚ p : Matrix R C ℚ
structure  w357961.v174784.w303464.w294455.v874962  @P/M78334.lean:18 (P.M78334) :: structure w294455.v874962 (τ τ' : w294455 C R) (f : Matrix C C ℚ) (g : Matrix R R ℚ) : Prop where col : ∀ c' c, f c' c ≠ 0 → c ≤ c' row : ∀ r' r, g r' r ≠ 0 → r ≤ r' out : τ'.v ᵥ* f = τ.v con : τ'.p * f = g * τ.p
structure  w357961.v174784.w303464.w294455.v874962  @P/M78334.lean:18 (P.M78334) :: structure w294455.v874962 (τ τ' : w294455 C R) (f : Matrix C C ℚ) (g : Matrix R R ℚ) : Prop where col : ∀ c' c, f c' c ≠ 0 → c ≤ c' row : ∀ r' r, g r' r ≠ 0 → r ≤ r' out : τ'.v ᵥ* f = τ.v con : τ'.p * f = g * τ.p
structure  w357961.v174784.w315049  @P/M27089.lean:17 (P.M27089) :: structure w315049 (V : Type) [Fintype V] [DecidableEq V] where val : ∀ {X : V → Type} [∀ v, Fintype (X v)], ((∀ v, X v) → ℚ) → ℝ G : ℝ g : Finset V → ℝ g_nonneg : ∀ S, 0 ≤ g S w131021 : ∀ S, g S ≤ G mono : ∀ {X Y : V → T
structure  w357961.v174784.w315049  @P/M27089.lean:15 (P.M27089) :: structure w315049 (V : Type) [Fintype V] [DecidableEq V] where val : ∀ {X : V → Type} [∀ v, Fintype (X v)], ((∀ v, X v) → ℚ) → ℝ G : ℝ g : Finset V → ℝ g_nonneg : ∀ S, 0 ≤ g S w131021 : ∀ S, g S ≤ G mono : ∀ {X Y : V → T
structure  w357961.v174784.w333854  @P/M24852.lean:19 (P.M24852) :: structure w333854 (r : w879198 (w142571 w656522) (w142571 w656522)) : Prop where w017790 : r.w633124 move : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (w142571 w656522)) (a : ι → Tag (w142571 w656522)) (m : Matr
structure  w357961.v174784.w333854  @P/M24852.lean:19 (P.M24852) :: structure w333854 (r : w879198 (w142571 w656522) (w142571 w656522)) : Prop where w017790 : r.w633124 move : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (w142571 w656522)) (a : ι → Tag (w142571 w656522)) (m : Matr
structure  w357961.v174784.w448677  @P/M24852.lean:32 (P.M24852) :: structure w448677 (r₀ : w879198 (w142571 w656522) (w142571 w656522)) (I : Finset w656522) : Type 1 where C : Type R : Type r : w879198 C R pc : w142571 w656522 → C pr : w142571 w656522 → R w592866 : w142571 w656522 → ℝ →
structure  w357961.v174784.w448677  @P/M24852.lean:34 (P.M24852) :: structure w448677 (r₀ : w879198 (w142571 w656522) (w142571 w656522)) (I : Finset w656522) : Type 1 where C : Type R : Type r : w879198 C R pc : w142571 w656522 → C pr : w142571 w656522 → R w592866 : w142571 w656522 → ℝ →
structure  w357961.v174784.w461013  @P/M11185.lean:15 (P.M11185) :: structure w461013 (r : w879198 E E) : Prop where w017790 : r.w633124 w580398 : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag E) (a : ι → Tag E) (m : Matrix κ (Option ι) ℚ) (ξ w005195 : E) (β β' θ : ℝ), θ ∈ Set.Icc (0 : ℝ)
structure  w357961.v174784.w461013  @P/M11185.lean:15 (P.M11185) :: structure w461013 (r : w879198 E E) : Prop where w017790 : r.w633124 w580398 : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag E) (a : ι → Tag E) (m : Matrix κ (Option ι) ℚ) (ξ w005195 : E) (β β' θ : ℝ), θ ∈ Set.Icc (0 : ℝ)
structure  w357961.v174784.w462933  @P/M33991.lean:37 (P.M33991) :: structure w462933 (T : (∀ v, X v) → ℚ) (ξ : E → ℝ) (Y : ℝ) (Γ : Type) [Group Γ] (ρ : ∀ v, Γ →* Equiv.Perm (X v)) : Prop where ne : T ≠ 0 w625194 : 0 ≤ Y range : ∀ e, 0 ≤ ξ e ∧ ξ e ≤ Y w030617 : ∀ x x', T x ≠ 0 → T x' ≠ 0
structure  w357961.v174784.w495768  @P/M41636.lean:65 (P.M41636) :: structure w495768 (F : Flat) (I : Finset w656522) (x : w142571 w656522) : Prop where one : ∀ y ≥ (0 : ℝ), Tendsto (fun j => (v908891 1 (v879065.v425603 _) (w928243 I j (w745815 x y))).ex F 1) v706521 (𝓝 (Real.exp (y ^ 2 
structure  w357961.v174784.w495768  @P/M41636.lean:66 (P.M41636) :: structure w495768 (F : Flat) (I : Finset w656522) (x : w142571 w656522) : Prop where one : ∀ y ≥ (0 : ℝ), Tendsto (fun j => (v908891 1 (v879065.v425603 _) (w928243 I j (w745815 x y))).ex F 1) v706521 (𝓝 (Real.exp (y ^ 2 
structure  w357961.v174784.w525525  @P/M53265.lean:48 (P.M53265) :: structure w525525 (w559729 : Flat) where M : w322504.{0} ℚ mass : M.v296260 = 1 F : w142571 w656522 → M.F move : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → w142571 w656522) (a : κ → ℝ) (g : Equiv.
structure  w357961.v174784.w525525  @P/M53265.lean:52 (P.M53265) :: structure w525525 (w559729 : Flat) where M : w322504.{0} ℚ mass : M.v296260 = 1 F : w142571 w656522 → M.F move : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → w142571 w656522) (a : κ → ℝ) (g : Equiv.

[lines 103-1082 of 1169 cut (266 KB); full output saved to /Users/ggjon/.local/share/opencode/shell/2ce470be5e375ed6cf31743bfb9bff7022e4e760/sh_27dafa4f4001hEG2PkuyB3biXl.out]

structure  w387988.v622112.w634954  @P/M22421.lean:32 (P.M22421) :: structure w634954 {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [NumberField L] where ι : L →+* ℂ ζ : L τ : (F →+* L) → ℍ ξ : (F →+* L) → Fin 3 → (Fin 2 → ZMod p) → L S : (L ≃ₐ
structure  w387988.v622112.w652785  @P/M30909.lean:147 (P.M30909) :: private structure w652785 (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (m : ℕ) : Prop where h2 : v 2 = 1 h3 : v 3 = 1 hg₂ : M.g₂ ∈ K hg₃ : M.g₃ ∈ K hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1 w738076 : v ⟨M.g₃, hg₃⟩ ≤ 1 hΔ : w027
structure  w387988.v622112.w696929  @P/M28639.lean:73 (P.M28639) :: private structure w696929 (p : ℕ) where v : Fin 2 → ZMod p ne : v ≠ 0 k : Fin 3
structure  w387988.v622112.w812824  @P/M81398.lean:21 (P.M81398) :: structure w812824 {A K : Type*} [AddCommGroup A] [Field K] (N : AddSubgroup A) (g₂ g₃ : K) (X Y : A → K) : Prop where w482450 : ∀ a ∉ N, Y a ^ 2 = 4 * X a ^ 3 - g₂ * X a - g₃ neg : ∀ a ∉ N, X (-a) = X a ∧ Y (-a) = -Y a p
structure  w387988.v752461.w076961  @P/M11383.lean:29 (P.M11383) :: structure w076961 (t : ZMod p) (N A r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → w012249 p) (n : ℕ) (m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → w012249 p) (R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ) : Pro
structure  w387988.v752461.w302273  @P/M78551.lean:11 (P.M78551) :: structure w302273 (p : ℕ) : Prop where one_lt : 1 < p pos : 0 < p ne_zero : p ≠ 0 ne_one : p ≠ 1 one_le : 1 ≤ p two_le : 2 ≤ p
inductive  w387988.w007212.w594332  @P/M72228.lean:13 (P.M72228) :: inductive w594332 where
structure  w387988.w013026  @P/M98465.lean:29 (P.M98465) :: private structure w013026 (W : ℤ → R) : Prop where zero : W 0 = 0 one : W 1 = 1 neg : ∀ n, W (-n) = -W n even : ∀ m, W (2 * m) * W 2 = W (m - 1) ^ 2 * W m * W (m + 2) - W (m - 2) * W m * W (m + 1) ^ 2 odd : ∀ m, W (2 * m
structure  w387988.w021741  @P/M22490.lean:46 (P.M22490) :: structure w021741 (g : ℍ → ℂ) (L : ℂ) : Prop where w634477 : ∀ τ : ℍ, 1 / 3 < τ.im → MDiffAt g τ ne_zero : ∀ τ : ℍ, 1 / 3 < τ.im → g τ ≠ 0 w313990 : L ≠ 0 tendsto : ∃ k : ℤ, Tendsto (fun τ : ℍ => g τ * qParam p τ ^ k) at
structure  w387988.w023435  @P/M69143.lean:15 (P.M69143) :: private structure w023435 (v : Valuation K ℤᵐ⁰) (γ : ℤᵐ⁰) : Prop where ne_zero : γ ≠ 0 lt_one : γ < 1 step : ∀ (z : K) (k : ℕ), v z < γ ^ k → v z ≤ γ ^ (k + 1)
structure  w387988.w023435  @P/M69143.lean:15 (P.M69143) :: private structure w023435 (v : Valuation K ℤᵐ⁰) (γ : ℤᵐ⁰) : Prop where ne_zero : γ ≠ 0 lt_one : γ < 1 step : ∀ (z : K) (k : ℕ), v z < γ ^ k → v z ≤ γ ^ (k + 1)
structure  w387988.w076961  @P/M01398.lean:95 (P.M01398) :: structure w076961 (t : ZMod p) (N A r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → w012249 p) (n : ℕ) (m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → w012249 p) (R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ) : Pro
structure  w387988.w076961  @P/M01398.lean:91 (P.M01398) :: structure w076961 (t : ZMod p) (N A r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → w012249 p) (n : ℕ) (m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → w012249 p) (R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ) : Pro
structure  w387988.w076961  @P/M01398.lean:91 (P.M01398) :: structure w076961 (t : ZMod p) (N A r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → w012249 p) (n : ℕ) (m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → w012249 p) (R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ) : Pro
structure  w387988.w078688  @P/M43743.lean:175 (P.M43743) :: structure w078688 (f : MvPowerSeries σ A) (v : ℂ) (M : ℝ) : Prop where w481949 : ∃ (g : (σ →₀ ℕ) → ℝ) (m : ℝ), HasSum g m ∧ m ≤ M ∧ ∀ e, ‖φ (MvPowerSeries.coeff e f)‖ * w776123 (fun _ => R) e ≤ g e hasSum : HasSum (fun e
structure  w387988.w093434  @P/M93401.lean:310 (P.M93401) :: private structure w093434 (g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) (Ψ : ℍ → ℂ) : Prop where w175600 : ∀ X, MDiff (f X) w014214 : MDiff Ψ w525100 : ∀ X τ, f X (ModularGro
structure  w387988.w093434  @P/M93401.lean:310 (P.M93401) :: private structure w093434 (g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) (Ψ : ℍ → ℂ) : Prop where w175600 : ∀ X, MDiff (f X) w014214 : MDiff Ψ w525100 : ∀ X τ, f X (ModularGro
structure  w387988.w135497.w202531  @P/M02999.lean:17 (P.M02999) :: structure w202531 (E : WeierstrassCurve L) (x₀ y₀ : L) : Prop where eqn : y₀ ^ 2 + E.a₁ * x₀ * y₀ + E.a₃ * y₀ = x₀ ^ 3 + E.a₂ * x₀ ^ 2 + E.a₄ * x₀ + E.a₆ dX : E.a₁ * y₀ = 3 * x₀ ^ 2 + 2 * E.a₂ * x₀ + E.a₄ w492105 : 2 * y
structure  w387988.w136318  @P/M43139.lean:15 (P.M43139) :: structure w136318 {K : Type} [Field K] (val : Valuation K (WithZero (Multiplicative ℤ))) (W : WeierstrassCurve K) : Prop where a₁_eq : W.a₁ = 0 a₂_eq : W.a₂ = 0 a₃_eq : W.a₃ = 0 w835782 : val W.a₄ ≤ 1 w334122 : val W.a₆ 
structure  w387988.w381591  @P/M75039.lean:15 (P.M75039) :: private structure w381591 (κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))) : Prop where det : ∀ X, (κ X).det = X.det pair : ∀ X Y, w624301 (κ X) (κ Y) = w624301 X Y smul : ∀ (k : ZMod p) X, κ (k • X) = k • κ X
structure  w387988.w381591  @P/M75039.lean:15 (P.M75039) :: private structure w381591 (κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))) : Prop where det : ∀ X, (κ X).det = X.det pair : ∀ X Y, w624301 (κ X) (κ Y) = w624301 X Y smul : ∀ (k : ZMod p) X, κ (k • X) = k • κ X
structure  w387988.w430892.w192698  @P/M10593.lean:11 (P.M10593) :: structure w192698 : Type 1 where k : Type [field : Field k] [numberField : NumberField k] r : ℕ ι : Type ρ : ι → MvPolynomial (Fin (r + 1)) k homogeneous : v178736 ρ ω : w473788 ρ G : ω.w606158 spanning : ω.v862333 close
structure  w387988.w430892.w192698.w101886  @P/M69911.lean:29 (P.M69911) :: structure w101886 (g : ℕ) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.v294081 Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω) (T : Finset (Fin (S.r + 1))) where H : AddSubgroup 
structure  w387988.w430892.w192698.w778601  @P/M48503.lean:26 (P.M48503) :: structure w778601 (g : ℕ) (θ : S.k) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.v294081 Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω) (C : Type) [Field C] [Algebr
structure  w387988.w430892.w424533  @P/M89142.lean:11 (P.M89142) :: structure w424533 (ρ : ι → MvPolynomial (Fin (r + 1)) k) : Type 1 where w300491 : ∀ (R : Type) [CommRing R] [Algebra k R], Type [group : ∀ (R : Type) [CommRing R] [Algebra k R], AddCommGroup (w300491 R)] map : ∀ {R S : T
structure  w387988.w430892.w436414  @P/M24910.lean:11 (P.M24910) :: structure w436414 (T : w424533 ρ) (t : ℕ) : Type 1 where w300491 : ∀ (R : Type) [CommRing R] [Algebra k R], Type [group : ∀ (R : Type) [CommRing R] [Algebra k R], AddCommGroup (w300491 R)] map : ∀ {R S : Type} [CommRing 
structure  w387988.w430892.w436414.v601116  @P/M17216.lean:44 (P.M17216) :: structure v601116 (E : w436414 T t) where sec : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R], {x : Fin (r + 1) → R // x b = 1 ∧ ∀ i, aeval x (ρ i) = 0} → E.w300491 R w807773 : ∀ (b : Fin (r + 1)) (R : Type) 
structure  w387988.w430892.w464983  @P/M91904.lean:11 (P.M91904) :: structure w464983 (ρ : ι → MvPolynomial (Fin (r + 1)) k) where r₁ : ℕ D : ℕ Φ : Fin (r₁ + 1) → MvPolynomial (Fin (r + 1)) k w667821 : Fin (r₁ + 1) → Fin (r + 1) w810337 : Fin (r₁ + 1) → MvPolynomial (Fin (r + 1)) k n₀ : 
structure  w387988.w430892.w473788  @P/M53349.lean:21 (P.M53349) :: structure w473788 (ρ : ι → MvPolynomial (Fin (r + 1)) k) where M : ℕ g : ℕ c : Fin g → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k Λ : Fin (r + 1) → Finset (Fin (r + 1)) homogeneous : ∀ a b l, (c a b l).IsHo
structure  w387988.w430892.w473788.w126505  @P/M79251.lean:11 (P.M79251) :: structure w473788.w126505 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : w473788 ρ) {K : Type} [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) where w821796 : ω.w40280
structure  w387988.w430892.w473788.w606158  @P/M53349.lean:75 (P.M53349) :: structure w606158 where group : ∀ (L : Type) [Field L] [Algebra k L], AddCommGroup (ω.v294081 L) n : ℕ law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k complete : ∀ (L : Type) [Field L] [Algebra k L
structure  w387988.w430892.w698835.v861911  @P/M88690.lean:12 (P.M88690) :: structure v861911 (r p : ℕ) (γ K : Type) [Field K] [CharZero K] where W : γ ⊕ Fin (r + 1) → K U : Finset γ T : Finset (Fin (r + 1)) D : T → Derivation ℚ K K Λ : Fin (r + 1) → Finset (Fin (r + 1)) o : Fin (r + 1) q : Fin 
structure  w387988.w430892.w698835.v861911.v724991  @P/M88690.lean:33 (P.M88690) :: structure v724991 [Fintype γ] (g : ℕ) : Prop where card_le : Fintype.card γ + r + p + 1 ≤ g w553629 : gen X.W = ⊤ indep : AlgebraicIndependent ℚ X.v size : ∀ i, w854558 g X.v (X.W i) dual : ∀ t, (∀ j, X.D t (X.W (.inl j)
structure  w387988.w430892.w725540  @P/M59692.lean:34 (P.M59692) :: structure w725540 {κ : Type} [Field κ] {r n : ℕ} (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ) (V : Type) [AddCommGroup V] where Has : V → (Fin (r + 1) → κ) → Prop w345183 : ∀ v, ∃ x, Has v x n
structure  w387988.w430892.w939290.v775962  @P/M05195.lean:46 (P.M05195) :: structure v775962 (S : w192698) (O : ValuationSubring S.E) extends w289150 S O where n : ℕ f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E S₀ : AddSubgroup (S.G.v294081 S.E) G₀ : AddSubgroup (S.G.v294081 S.E) n_ne_z
structure  w387988.w430892.w939290.w289150  @P/M07082.lean:10 (P.M07082) :: structure w289150 (S : w192698) (O : ValuationSubring S.E) : Type where o : Fin (S.r + 1) e : Fin (S.r + 1) → S.E w821796 : S.ω.w402805 o e w611990 : (0 : S.G.v294081 S.E).v753664 e integral : ∀ l, e l ∈ O add : ∀ (p q :
structure  w387988.w434199  @P/M40439.lean:23 (P.M40439) :: structure w434199 : Prop where kronecker : w079657 w509322 : w210971 w611655 : w782678 w342277 : w944028 w688432 : w704753 symmetric : w039463 w157794 : w205310 w816061 : w356851 separation : w786731 linear : w198060 w08
inductive  w387988.w477102  @P/M33931.lean:11 (P.M33931) :: inductive w477102 : ℕ → Type
structure  w387988.w478571  @P/M66912.lean:52 (P.M66912) :: structure w478571 (F L : Type) [Field F] [Field L] [Algebra F L] (W : WeierstrassCurve F) (p : ℕ) (ι : L →+* ℂ) (ζ : L) where e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point w792893 : Function.Injective e w634639
structure  w387988.w530595.v801307.w836271  @P/M44629.lean:45 (P.M44629) :: structure w836271 : Prop where line : w283900 → w816580 model : w152914 → w910153 → w583915 → w172633 → w816580 → w072280 w973558 : ∀ G G', Lift G G' → w830581 G → w023300 G' common : w957346 w047426 : w957346 → w994334 
structure  w387988.w530595.w836271  @P/M15303.lean:175 (P.M15303) :: structure w836271 : Prop where thin : w518818 w030589 : ∀ G G', Lift G G' → w530654 G' w774331 : ∀ G G', v383889 1 G G' → w171614 G → w530654 G → w830581 G' branch : w152914 w045661 : w861408 → w283900 → w910153 w301892 
structure  w387988.w607049.v963597  @P/M33429.lean:11 (P.M33429) :: structure v963597 (k : Type) [Field k] [NumberField k] (r : ℕ) : Type 1 where K : Type [field : Field K] [charZero : CharZero K] [algebra : Algebra k K] ξ : Fin (r + 1) → K o : Fin (r + 1) one : ξ o = 1 adjoin : Intermed
structure  w387988.w607049.w352902  @P/M69270.lean:12 (P.M69270) :: structure w352902 (ρ : ι → MvPolynomial (Fin (r + 1)) k) where M : ℕ g : ℕ c : Fin g → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k homogeneous : ∀ a b l, (c a b l).IsHomogeneous M glue : ∀ (L : Type) [Field 
structure  w387988.w607049.w618655.w569693  @P/M92149.lean:13 (P.M92149) :: structure w569693 (G w' : ℕ → ℕ) {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (T₀ : Finset ι) (ρ₀ : ι → MvPolynomial ι ℤ) (x : ι → F) (m₀ : ℕ) : Type 1 where T : Finset ι ρ : ι → MvPolynomial ι ℤ m : ℕ le : m ≤ (w7
structure  w387988.w607049.w618655.w870827  @P/M37522.lean:22 (P.M37522) :: structure w870827 (G : ℕ → ℕ) {k : Type} [Field k] [NumberField k] (θ : k) {ι : Type} (ρ : ι → MvPolynomial (Fin (r + 1)) k) (μ : MvPolynomial Unit ℤ) (qs : MvPolynomial (Option (Fin (r + 1))) ℤ) (e : ℕ) {F : Type} [Fiel
structure  w387988.w610544.v421866  @P/M39135.lean:51 (P.M39135) :: structure v421866 (K : Type) [Field K] : Type 1 where P : Type [fintype : Fintype P] val : P → Valuation K (WithZero (Multiplicative ℤ)) w : P → ℝ w_nonneg : ∀ p, 0 ≤ w p w199037 : K →+* K Γ : Set K w778560 : ∀ u ∈ Γ, u 
structure  w387988.w610544.v421866.w192698  @P/M39135.lean:92 (P.M39135) :: structure w192698 (A : Finset K) (l q B : ℕ) (M M₀ : ℝ) : Prop where mem : ∀ u ∈ A, u ∈ X.Γ neg : ∀ u ∈ A, -u ∈ A two_le : 2 ≤ l bound : v475981 (2 * l) A M lower : v475981 (2 * l - 2) A M₀ w312980 : X.w133511 q B
structure  w387988.w610544.w836271  @P/M87127.lean:94 (P.M87127) :: structure w836271 : Prop where w603025 : w527779 w195320 : w925949 square : v398232 w968327 : w968281 w102475 : w675371 w004748 : w743711 cover : v748001 w867326 : w164579 w922021 : w122520 w523297 : w449316 w919120 : w2
structure  w387988.w623502.w285726  @P/M57159.lean:33 (P.M57159) :: structure w285726 : Prop where w946033 : ∀ B m t R C : ℕ, B < m ^ 2 → 10200 ≤ m → 136 * (2 * m ^ 2 + 10) ≤ t + 1 → w891021 (m ^ 2) 2 t R C → w133848 B (m ^ 2) (2 * m) R (C + 10) w261086 : ∀ B M n R C : ℕ, w133848 B M n R
structure  w387988.w648450.w903936  @P/M55964.lean:54 (P.M55964) :: structure w903936 (ν : AddValuation Ω (WithTop ℝ)) (κ : A →+* Ω) (x₁ x₂ : Ω) (Λ : WithTop ℝ) (D : ℕ) : Prop where coeff : ∀ z, 0 ≤ ν (κ z) left : 0 ≤ ν x₁ right : 0 ≤ ν x₂ w596744 : Λ ≤ ν (x₁ ^ (D + 1)) w173872 : Λ ≤ ν (
structure  w387988.w648450.w903936  @P/M55964.lean:54 (P.M55964) :: structure w903936 (ν : AddValuation Ω (WithTop ℝ)) (κ : A →+* Ω) (x₁ x₂ : Ω) (Λ : WithTop ℝ) (D : ℕ) : Prop where coeff : ∀ z, 0 ≤ ν (κ z) left : 0 ≤ ν x₁ right : 0 ≤ ν x₂ w596744 : Λ ≤ ν (x₁ ^ (D + 1)) w173872 : Λ ≤ ν (
structure  w387988.w660059.w652785  @P/M61855.lean:87 (P.M61855) :: structure w652785 : Prop where hΔ : E.Δ ≠ 0 hp : p.Prime w729210 : 5 ≤ p w911673 : w.valuation L (6 * p : L) = 1 hc : w.valuation L (E.c₄ ^ 3) ≤ w.valuation L E.Δ
structure  w387988.w699184  @P/M14444.lean:99 (P.M14444) :: structure w699184 (c : w708722 p) (m₀ N₀ : ℕ) (t : ZMod p) (A r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → w012249 p) (n : ℕ) (m : w892617 p → Fin r → Fin r → w012249 p) (R : w892617 p → ℍ → ℍ → ℂ) : Prop where pos : 0 < 
structure  w387988.w699184  @P/M14444.lean:99 (P.M14444) :: structure w699184 (c : w708722 p) (m₀ N₀ : ℕ) (t : ZMod p) (A r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → w012249 p) (n : ℕ) (m : w892617 p → Fin r → Fin r → w012249 p) (R : w892617 p → ℍ → ℍ → ℂ) : Prop where pos : 0 < 
structure  w387988.w699184  @P/M14444.lean:99 (P.M14444) :: structure w699184 (c : w708722 p) (m₀ N₀ : ℕ) (t : ZMod p) (A r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → w012249 p) (n : ℕ) (m : w892617 p → Fin r → Fin r → w012249 p) (R : w892617 p → ℍ → ℍ → ℂ) : Prop where pos : 0 < 
structure  w387988.w804548  @P/M96274.lean:14 (P.M96274) :: structure w804548 (F : Type) [Field F] (d : ℕ) where form : Fin 2 → MvPolynomial (Fin 2) F homogeneous : ∀ e, (form e).IsHomogeneous d w863547 : ∀ x : Fin 2 → AlgebraicClosure F, (∀ e, aeval x (form e) = 0) → x = 0
structure  w387988.w875162.v907411  @P/M28044.lean:58 (P.M28044) :: structure v907411 (Λ : PeriodPair) (η : ℂ →ₗ[ℝ] ℂ) (θ : ℂ → ℂ) : Prop where differentiable : Differentiable ℂ θ zero_iff : ∀ z, θ z = 0 ↔ z ∈ Λ.lattice simple : ∀ z ∈ Λ.lattice, deriv θ z ≠ 0 period : ∀ ω ∈ Λ.lattice, ∃ 
structure  w387988.w875162.w533550  @P/M28044.lean:126 (P.M28044) :: structure w533550 : Prop where order : w944816 w885065 : w069700 count : w348619 w515110 : w914200 w262700 : w974887 theta : w831864 zeros : w142919 w727006 : w009347 translation : w493567 w864399 : w003660 w679122 : w93
inductive  w387988.w880666  @P/M33931.lean:14 (P.M33931) :: inductive w880666 : ℕ → Type
structure  w387988.w897473.Base  @P/M43764.lean:11 (P.M43764) :: structure Base (σ : Type) : Type 1 where k : Type [field : Field k] [charZero : CharZero k] b : σ → k adjoin_eq : adjoin ℚ (Set.range b) = ⊤
structure  w387988.w897473.v100803  @P/M32676.lean:11 (P.M32676) :: structure v100803 (R M : Type) [CommRing R] [Algebra ℚ R] (L : ℕ) where V : (M → ℤ) → ℝ → ℕ → Set R mono : ∀ α ρ ρ' l l', ρ ≤ ρ' → l ≤ l' → V α ρ l ⊆ V α ρ' l' zero_mem : ∀ α ρ l, 0 ∈ V α ρ l one_mem : 1 ∈ V 0 0 0 neg_me
structure  w387988.w897473.v100803  @P/M32676.lean:11 (P.M32676) :: structure v100803 (R M : Type) [CommRing R] [Algebra ℚ R] (L : ℕ) where V : (M → ℤ) → ℝ → ℕ → Set R mono : ∀ α ρ ρ' l l', ρ ≤ ρ' → l ≤ l' → V α ρ l ⊆ V α ρ' l' zero_mem : ∀ α ρ l, 0 ∈ V α ρ l one_mem : 1 ∈ V 0 0 0 neg_me
structure  w387988.w897473.v354052  @P/M38282.lean:11 (P.M38282) :: structure v354052 (k K : Type) [Field k] [Field K] [Algebra k K] where t : K transcendental : Transcendental k t m : ℕ ω : Basis (Fin (m + 1)) k⟮t⟯ K d : Fin (m + 1) → ℕ w692732 : ω 0 = 1 d_zero : d 0 = 0 d_pos : ∀ l, l 
structure  w387988.w897473.v499093  @P/M38282.lean:40 (P.M38282) :: structure v499093 (D : Derivation k K K) (ι : Type) [DecidableEq ι] : Type 1 where L : Type [field : Field L] [charZero : CharZero L] [algebra : Algebra k L] x : ι → K →ₐ[k] L independent : ∀ i (n : ℕ) (f : Fin n → K), L
structure  w387988.w897473.v686540  @P/M25834.lean:23 (P.M25834) :: structure v686540 (𝓑 : v354052 F K) (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ) : Prop where w482450 : w030724 F K model : w887255 P 𝓑.t y degree : w027929 P g height_le : v319926 P ≤ H smooth : 𝓑.v374654 integral : ∀ f : K, I
structure  w387988.w897473.v686540  @P/M25834.lean:23 (P.M25834) :: structure v686540 (𝓑 : v354052 F K) (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ) : Prop where w482450 : w030724 F K model : w887255 P 𝓑.t y degree : w027929 P g height_le : v319926 P ≤ H smooth : 𝓑.v374654 integral : ∀ f : K, I
structure  w387988.w897473.v938478  @P/M48012.lean:19 (P.M48012) :: structure v938478 (P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)) : Type 1 where E : Type [field : Field E] [charZero : CharZero E] [algebra : Algebra k E] [algebra' : Algebra P.L E] [w719260 : IsScalarTower k P.L E] y : K →ₐ[k] E ind
structure  w387988.w897473.w112320  @P/M25834.lean:46 (P.M25834) :: structure w112320 {D : Derivation F K K} {ι : Type} [DecidableEq ι] (P : v499093 D ι) (z : v294081 P.L F) (O : ι → v566686 F K) : Prop where mem : ∀ i, ∀ f ∈ (O i).1, P.x i f ∈ z.A ∧ z.val (P.x i f) = v080867 (O i) f con
structure  w387988.w897473.w112320  @P/M25834.lean:46 (P.M25834) :: structure w112320 {D : Derivation F K K} {ι : Type} [DecidableEq ι] (P : v499093 D ι) (z : v294081 P.L F) (O : ι → v566686 F K) : Prop where mem : ∀ i, ∀ f ∈ (O i).1, P.x i f ∈ z.A ∧ z.val (P.x i f) = v080867 (O i) f con
structure  w387988.w897473.w231818  @P/M25834.lean:56 (P.M25834) :: structure w231818 (𝓑 : v354052 F K) (q : 𝓑.v185394 → v566686 F K) {M : Type} [DecidableEq M] (x : M → v566686 F K) (Γ : Finset K) {L : ℕ} (S : v100803 F M L) : Prop where deriv : ∀ i, ∀ f ∈ Γ, f ∈ (x i).1 ∧ ∀ j : ℕ, j ≤ 
structure  w387988.w897473.w231818  @P/M25834.lean:56 (P.M25834) :: structure w231818 (𝓑 : v354052 F K) (q : 𝓑.v185394 → v566686 F K) {M : Type} [DecidableEq M] (x : M → v566686 F K) (Γ : Finset K) {L : ℕ} (S : v100803 F M L) : Prop where deriv : ∀ i, ∀ f ∈ Γ, f ∈ (x i).1 ∧ ∀ j : ℕ, j ≤ 
structure  w387988.w897473.w233111  @P/M48012.lean:81 (P.M48012) :: structure w233111 (e : ℕ) where O : Subalgebra P.L Y.E mat : O →ₐ[P.L] Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) P.L w050415 : ∀ j, ∀ f ∈ O, Y.pd j f ∈ O w678673 : ∀ j (f : O), mat ⟨_, w050415 j f f.2⟩ = (mat f).map (P.pd j
structure  w387988.w897473.w262670  @P/M48012.lean:51 (P.M48012) :: structure w262670 : Type 1 where Λ : Type O : Λ → Subalgebra P.L Y.E pt : 𝓑.v185394 ⊕ ι ↪ Λ inf : Λ w658998 : ∀ p, pt p ≠ inf const : ∀ f, (∀ l, f ∈ O l) → ∃ c, algebraMap P.L Y.E c = f w050415 : ∀ j l, ∀ f ∈ O l, Y.pd j
structure  w387988.w897473.w446784.w125630  @P/M25927.lean:14 (P.M25927) :: structure w125630 (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (M n c : ℕ) (A : ℝ) where x : K b : Fin M → K T : Fin M → Fin M → Fin M → F[X] δ : Derivation F K K ε : F Q : F[X] e : Option (Fin M) → Fin
inductive  w387988.w897473.w466848.w997197  @P/M51891.lean:14 (P.M51891) :: inductive w997197 (z : v294081 L F) (gen : ℕ → Set L) : ℕ → ℕ → L → Prop
structure  w387988.w897473.w528823  @P/M11539.lean:42 (P.M11539) :: structure w528823 {L A : Type} [Field L] (W : Submodule L (A → L)) (n : ℕ) (ℋ : Finset (MvPolynomial A L)) : Prop where homogeneous : ∀ H ∈ ℋ, H.IsHomogeneous n invariant : ∀ H ∈ ℋ, ∀ w ∈ W, MvPolynomial.aeval (fun a => 
structure  w387988.w897473.w561820  @P/M38282.lean:77 (P.M38282) :: structure w561820 {M : Type} [DecidableEq M] (p : M → ι) (Γ : Finset P.L) (S : w645814 P.L M) : Prop where w353121 : ∀ g ∈ Γ, g ∈ S.V 0 1 w628129 : ∀ i, ∀ f ∈ P.v121055 (insert (.inr (p i)) (Set.range Sum.inl)), P.pd (.i
structure  w387988.w897473.w645814  @P/M11539.lean:10 (P.M11539) :: structure w645814 (R M : Type) [CommRing R] [Algebra ℚ R] where V : (M → ℤ) → ℝ → Submodule ℚ R mono : ∀ α ρ ρ', ρ ≤ ρ' → V α ρ ≤ V α ρ' one_mem : 1 ∈ V 0 0 mul_mem : ∀ α β ρ ρ' a b, a ∈ V α ρ → b ∈ V β ρ' → a * b ∈ V (α
inductive  w387988.w897473.w730643  @P/M85351.lean:21 (P.M85351) :: private inductive w730643 (S : v100803 R M L) (wt : J → M → ℤ) : (M → ℤ) → ℝ → ℕ → MvPolynomial J R → Prop
structure  w387988.w897473.w861345.w600341  @P/M95529.lean:79 (P.M95529) :: structure w600341 (k : Type) [Field k] [Algebra k K] (t : K) (ω : ι → K) : Prop where integral : ∀ l, IsIntegral (Algebra.adjoin k {t}) (ω l) w223354 : ∀ f : K, IsIntegral (Algebra.adjoin k {t}) f → ∃ c : ι → k[X], f = ∑
structure  w387988.w897473.w887255  @P/M52362.lean:27 (P.M52362) :: structure w887255 (G : k[X][X]) (t y : K) : Prop where transcendental : Transcendental k t adjoin_eq : k⟮t, y⟯ = ⊤ root : G.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = 0 natDegree_pos : 0 < G.natDegree natDegree_eq : G.
structure  w387988.w897473.w909978  @P/M11539.lean:34 (P.M11539) :: structure w909978 [Fintype M] (c : M → R) (A : M → ℕ → M → ℕ → R) (κ : PowerSeries R) (γ χ : M → ℕ → PowerSeries R) : Prop where const : PowerSeries.constantCoeff κ = 1 principal : ∀ n i k, PowerSeries.X ^ n ∣ γ i k - ∑ 
structure  w387988.w898504.v750023  @P/M77800.lean:60 (P.M77800) :: structure v750023 (K : Type) [Field K] [NumberField K] where A' : Finset K n : HeightOneSpectrum (𝓞 K) → ℤ lam : Setoid K mu : Setoid K F : Setoid (K × K)
structure  w387988.w898504.w403676  @P/M77800.lean:12 (P.M77800) :: structure w403676 (Ω : Type) where supp : Finset Ω w : Ω → ℝ
structure  w387988.w898504.w836271  @P/M46938.lean:239 (P.M46938) :: structure w836271 : Prop where w112242 : w003576 w180964 : w435369 w907906 : w387613 w237268 : w333643 w684684 : w263807 w678465 : w112746 w353806 : w020182 w629875 : w627190 w097710 : w109878 count : v028199 w231628 : w
structure  w387988.w922212  @P/M76740.lean:18 (P.M76740) :: private structure w922212 (W : WeierstrassCurve (LaurentSeries K)) (W₀ : WeierstrassCurve K) : Prop where short : W.a₁ = 0 ∧ W.a₂ = 0 ∧ W.a₃ = 0 w273663 : W₀.a₁ = 0 ∧ W₀.a₂ = 0 ∧ W₀.a₃ = 0 w741280 : w487342 W.a₄ W₀.a₄ w9
structure  w387988.w939033  @P/M74179.lean:11 (P.M74179) :: structure w939033 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 F)) (P : HeightOneSpectrum (𝓞 L)) (u : L) (W : WeierstrassCurve L) (e : (F

---

## Assistant

_Thinking:_

Analyzing deduplication by full_name and summarizing distinct counts with hubs, boundaries, and readable leaves.

_Thinking:_

Defining deduplication keys and scoping dump_core.py outputs to depth-3 subnamespaces and hub modules.

_Thinking:_

Expanding the dump to include hub and boundary modules and defining edge aggregation and naming scope limits.

**Tool: shell**

**Input:**
```json
{
  "command": "python3 - << 'PY'\nimport sqlite3, collections\ncon=sqlite3.connect('index/repo.sqlite'); con.row_factory=sqlite3.Row\n# indegree union\ngraph={}\nmods=[r['module'] for r in con.execute(\"SELECT module FROM modules\")]\nmodset=set(mods)\nindeg=collections.Counter(); indegv=collections.Counter()\nfor src,dst in con.execute(\"SELECT src_module, dst_module FROM imports\"):\n    if dst in modset:\n        indegv[dst]+=1\nedges=set()\nfor src,dst in con.execute(\"SELECT src_module, dst_module FROM imports\"):\n    if dst in modset: edges.add((src,dst))\nfor s,d in edges: indeg[d]+=1\n# modules defining root (canonical decls? all decls)\ndefining={}\nfor root in ('w357961','w387988','w439130','w920300'):\n    s=set()\n    for (m,) in con.execute(\"SELECT DISTINCT defined_in_module FROM declarations WHERE enclosing_namespace=? OR enclosing_namespace LIKE ?\", (root, root+'.%')):\n        s.add(m)\n    defining[root]=s\n    print(root, \"defining modules\", len(s))\nfor root in ('w357961','w387988'):\n    ranked=sorted(defining[root], key=lambda m:(-indeg[m],-indegv[m],m))[:60]\n    print(f\"\\n=== {root} top hubs (module topo, variants, projects, canonical decls, size) ===\")\n    minfo={r['module']:r for r in con.execute(\"SELECT * FROM modules\")}\n    for i,m in enumerate(ranked[:60],1):\n        mm=minfo[m]\n        ndecl=con.execute(\"SELECT COUNT(*) FROM declarations WHERE defined_in_module=? AND defined_in_sha256=?\", (m, mm['canonical_sha'])).fetchone()[0]\n        kinds=collections.Counter(r[0] for r in con.execute(\"SELECT kind FROM declarations WHERE defined_in_module=? AND defined_in_sha256=?\", (m, mm['canonical_sha'])))\n        # namespaces defined in canonical\n        nss=collections.Counter(r[0].split('.')[0]+'.'+(r[0].split('.')[1] if '.' in r[0] else '') for r in con.execute(\"SELECT enclosing_namespace FROM declarations WHERE defined_in_module=? AND defined_in_sha256=?\", (m, mm['canonical_sha'])))\n        print(f\"{i:2} {m} topo={mm['topo_layer']} var={mm['n_variants']} proj={bin(mm['project_mask']).count('1')} indeg={indeg[m]}/{indegv[m]} decls={ndecl} {dict(kinds)} rel={mm['relpath']} topns={nss.most_common(2)}\")\nPY"
}
```

w357961 defining modules 2268
w387988 defining modules 3215
w439130 defining modules 13561
w920300 defining modules 2664

=== w357961 top hubs (module topo, variants, projects, canonical decls, size) ===
 1 P.M74183 topo=47 var=2 proj=15 indeg=214/273 decls=24 {'theorem': 24} rel=P/M74183.lean topns=[('w357961.w080701', 24)]
 2 P.M10674 topo=15 var=2 proj=15 indeg=174/197 decls=48 {'theorem': 48} rel=P/M10674.lean topns=[('w357961.w903466', 48)]
 3 P.M88122 topo=19 var=2 proj=15 indeg=166/236 decls=12 {'theorem': 12} rel=P/M88122.lean topns=[('w357961.w560912', 12)]
 4 P.M62551 topo=62 var=2 proj=15 indeg=133/167 decls=39 {'theorem': 38, 'def': 1} rel=P/M62551.lean topns=[('w357961.w080701', 39)]
 5 P.M68071 topo=57 var=2 proj=15 indeg=126/173 decls=21 {'theorem': 21} rel=P/M68071.lean topns=[('w357961.w080701', 21)]
 6 P.M28661 topo=55 var=2 proj=15 indeg=90/112 decls=91 {'def': 17, 'theorem': 71, 'structure': 3} rel=P/M28661.lean topns=[('w357961.w080701', 91)]
 7 P.M01722 topo=53 var=2 proj=15 indeg=83/128 decls=27 {'theorem': 27} rel=P/M01722.lean topns=[('w357961.w080701', 27)]
 8 P.M50030 topo=66 var=2 proj=15 indeg=77/113 decls=29 {'theorem': 29} rel=P/M50030.lean topns=[('w357961.w080701', 29)]
 9 P.M89781 topo=93 var=2 proj=15 indeg=77/85 decls=22 {'structure': 1, 'theorem': 20, 'abbrev': 1} rel=P/M89781.lean topns=[('w357961.w080701', 22)]
10 P.M71103 topo=18 var=2 proj=15 indeg=74/104 decls=34 {'theorem': 34} rel=P/M71103.lean topns=[('w357961.w560912', 34)]
11 P.M26091 topo=146 var=2 proj=15 indeg=73/75 decls=28 {'theorem': 28} rel=P/M26091.lean topns=[('w357961.w080701', 28)]
12 P.M70893 topo=49 var=2 proj=15 indeg=72/96 decls=26 {'theorem': 26} rel=P/M70893.lean topns=[('w357961.w080701', 26)]
13 P.M28137 topo=9 var=2 proj=14 indeg=72/85 decls=67 {'theorem': 63, 'def': 4} rel=P/M28137.lean topns=[('w357961.w560388', 67)]
14 P.M07097 topo=60 var=2 proj=15 indeg=71/95 decls=24 {'theorem': 24} rel=P/M07097.lean topns=[('w357961.w904492', 24)]
15 P.M99878 topo=17 var=2 proj=15 indeg=69/85 decls=24 {'theorem': 24} rel=P/M99878.lean topns=[('w357961.w560912', 24)]
16 P.M78089 topo=70 var=2 proj=15 indeg=66/94 decls=42 {'theorem': 42} rel=P/M78089.lean topns=[('w357961.v746865', 42)]
17 P.M44118 topo=8 var=2 proj=14 indeg=64/75 decls=42 {'theorem': 41, 'def': 1} rel=P/M44118.lean topns=[('w357961.w560388', 42)]
18 P.M65867 topo=17 var=2 proj=15 indeg=64/69 decls=3 {'theorem': 3} rel=P/M65867.lean topns=[('w357961.w903466', 3)]
19 P.M65838 topo=26 var=2 proj=15 indeg=63/95 decls=8 {'theorem': 8} rel=P/M65838.lean topns=[('w357961.w560912', 7), ('w357961.', 1)]
20 P.M88747 topo=59 var=2 proj=15 indeg=60/87 decls=36 {'theorem': 36} rel=P/M88747.lean topns=[('w357961.w080701', 36)]
21 P.M94378 topo=126 var=2 proj=15 indeg=59/62 decls=18 {'theorem': 16, 'def': 2} rel=P/M94378.lean topns=[('w357961.w080701', 18)]
22 P.M21443 topo=175 var=2 proj=15 indeg=59/60 decls=3 {'theorem': 1, 'structure': 1, 'abbrev': 1} rel=P/M21443.lean topns=[('w357961.w560388', 3)]
23 P.M27881 topo=38 var=2 proj=15 indeg=58/59 decls=35 {'theorem': 31, 'abbrev': 1, 'structure': 1, 'class': 1, 'def': 1} rel=P/M27881.lean topns=[('w357961.w075803', 35)]
24 P.M17602 topo=24 var=2 proj=15 indeg=57/84 decls=55 {'theorem': 55} rel=P/M17602.lean topns=[('w357961.w560912', 55)]
25 P.M22305 topo=59 var=2 proj=15 indeg=56/59 decls=6 {'theorem': 6} rel=P/M22305.lean topns=[('w357961.w080701', 6)]
26 P.M17797 topo=46 var=2 proj=15 indeg=55/87 decls=42 {'theorem': 41, 'abbrev': 1} rel=P/M17797.lean topns=[('w357961.w080701', 42)]
27 P.M80661 topo=65 var=2 proj=15 indeg=55/74 decls=34 {'def': 3, 'theorem': 30, 'structure': 1} rel=P/M80661.lean topns=[('w357961.w080701', 34)]
28 P.M14500 topo=6 var=2 proj=14 indeg=54/59 decls=6 {'def': 1, 'theorem': 5} rel=P/M14500.lean topns=[('w357961.w560388', 6)]
29 P.M81211 topo=10 var=2 proj=14 indeg=54/59 decls=25 {'theorem': 24, 'def': 1} rel=P/M81211.lean topns=[('w357961.w560388', 25)]
30 P.M67268 topo=48 var=2 proj=15 indeg=50/67 decls=11 {'theorem': 11} rel=P/M67268.lean topns=[('w357961.w080701', 11)]
31 P.M00188 topo=27 var=2 proj=15 indeg=49/77 decls=15 {'theorem': 15} rel=P/M00188.lean topns=[('w357961.w560912', 12), ('w357961.', 3)]
32 P.M81169 topo=63 var=2 proj=15 indeg=49/65 decls=19 {'theorem': 19} rel=P/M81169.lean topns=[('w357961.w080701', 19)]
33 P.M94734 topo=95 var=2 proj=15 indeg=47/59 decls=11 {'theorem': 11} rel=P/M94734.lean topns=[('w357961.w080701', 11)]
34 P.M73837 topo=128 var=2 proj=15 indeg=47/50 decls=19 {'def': 1, 'theorem': 18} rel=P/M73837.lean topns=[('w357961.w080701', 19)]
35 P.M59184 topo=124 var=2 proj=15 indeg=46/50 decls=23 {'theorem': 22, 'def': 1} rel=P/M59184.lean topns=[('w357961.w080701', 23)]
36 P.M69642 topo=69 var=1 proj=15 indeg=45/67 decls=41 {'def': 37, 'structure': 4} rel=P/M69642.lean topns=[('w357961.v622112', 24), ('w357961.v746865', 10)]
37 P.M07387 topo=27 var=2 proj=15 indeg=45/66 decls=27 {'theorem': 25, 'structure': 1, 'def': 1} rel=P/M07387.lean topns=[('w357961.w560912', 27)]
38 P.M52114 topo=68 var=2 proj=15 indeg=45/63 decls=22 {'theorem': 22} rel=P/M52114.lean topns=[('w357961.w080701', 22)]
39 P.M52599 topo=59 var=2 proj=15 indeg=43/59 decls=7 {'theorem': 7} rel=P/M52599.lean topns=[('w357961.w903466', 5), ('w357961.w080701', 2)]
40 P.M94857 topo=56 var=2 proj=15 indeg=43/59 decls=17 {'theorem': 17} rel=P/M94857.lean topns=[('w357961.w903466', 12), ('w357961.w080701', 5)]
41 P.M14974 topo=68 var=2 proj=15 indeg=41/51 decls=30 {'theorem': 29, 'def': 1} rel=P/M14974.lean topns=[('w357961.w080701', 30)]
42 P.M19127 topo=39 var=2 proj=15 indeg=40/56 decls=29 {'theorem': 28, 'def': 1} rel=P/M19127.lean topns=[('w357961.w904492', 28), ('w357961.', 1)]
43 P.M11882 topo=78 var=2 proj=15 indeg=39/59 decls=14 {'theorem': 14} rel=P/M11882.lean topns=[('w357961.w075803', 14)]
44 P.M13756 topo=106 var=2 proj=15 indeg=39/51 decls=68 {'def': 13, 'theorem': 51, 'structure': 3, 'abbrev': 1} rel=P/M13756.lean topns=[('w357961.w080701', 68)]
45 P.M45441 topo=76 var=2 proj=15 indeg=38/65 decls=29 {'theorem': 29} rel=P/M45441.lean topns=[('w357961.v622112', 29)]
46 P.M26432 topo=25 var=2 proj=15 indeg=38/64 decls=18 {'structure': 1, 'theorem': 17} rel=P/M26432.lean topns=[('w357961.w560912', 16), ('w357961.w919496', 2)]
47 P.M87874 topo=18 var=2 proj=15 indeg=38/57 decls=19 {'theorem': 19} rel=P/M87874.lean topns=[('w357961.w924590', 13), ('w357961.w322504', 6)]
48 P.M58801 topo=18 var=2 proj=14 indeg=38/49 decls=14 {'theorem': 12, 'def': 2} rel=P/M58801.lean topns=[('w357961.w560388', 14)]
49 P.M19347 topo=7 var=2 proj=15 indeg=38/44 decls=21 {'theorem': 21} rel=P/M19347.lean topns=[('w357961.w903466', 21)]
50 P.M59505 topo=5 var=2 proj=15 indeg=37/42 decls=58 {'def': 13, 'theorem': 44, 'structure': 1} rel=P/M59505.lean topns=[('w357961.w560912', 58)]
51 P.M77897 topo=28 var=2 proj=15 indeg=36/67 decls=8 {'theorem': 8} rel=P/M77897.lean topns=[('w357961.w560912', 8)]
52 P.M60539 topo=4 var=2 proj=15 indeg=35/60 decls=25 {'theorem': 24, 'def': 1} rel=P/M60539.lean topns=[('w357961.v747052', 18), ('w357961.', 7)]
53 P.M84161 topo=56 var=2 proj=15 indeg=35/54 decls=40 {'structure': 1, 'abbrev': 3, 'theorem': 27, 'def': 9} rel=P/M84161.lean topns=[('w357961.w080701', 40)]
54 P.M72875 topo=57 var=2 proj=15 indeg=32/47 decls=28 {'theorem': 28} rel=P/M72875.lean topns=[('w357961.w080701', 28)]
55 P.M30734 topo=67 var=2 proj=15 indeg=32/44 decls=24 {'structure': 2, 'theorem': 21, 'def': 1} rel=P/M30734.lean topns=[('w357961.w080701', 24)]
56 P.M12300 topo=72 var=2 proj=15 indeg=31/47 decls=22 {'theorem': 22} rel=P/M12300.lean topns=[('w357961.w080701', 22)]
57 P.M31879 topo=66 var=2 proj=15 indeg=31/36 decls=37 {'theorem': 36, 'def': 1} rel=P/M31879.lean topns=[('w357961.w080701', 37)]
58 P.M50779 topo=71 var=2 proj=15 indeg=30/49 decls=41 {'theorem': 41} rel=P/M50779.lean topns=[('w357961.v746865', 41)]
59 P.M80787 topo=2 var=2 proj=15 indeg=30/46 decls=85 {'def': 4, 'theorem': 81} rel=P/M80787.lean topns=[('w357961.v747052', 85)]
60 P.M86677 topo=41 var=2 proj=15 indeg=29/38 decls=26 {'theorem': 26} rel=P/M86677.lean topns=[('w357961.w904492', 26)]

=== w387988 top hubs (module topo, variants, projects, canonical decls, size) ===
 1 P.M25666 topo=10 var=2 proj=4 indeg=58/92 decls=31 {'def': 31} rel=P/M25666.lean topns=[('w387988.', 31)]
 2 P.M29757 topo=3 var=1 proj=1 indeg=57/57 decls=70 {'def': 70} rel=P/M29757.lean topns=[('w387988.', 70)]
 3 P.M39924 topo=11 var=1 proj=1 indeg=57/57 decls=20 {'structure': 1, 'def': 19} rel=P/M39924.lean topns=[('w387988.v622112', 20)]
 4 P.M99787 topo=3 var=1 proj=11 indeg=47/48 decls=33 {'lemma': 14, 'theorem': 18, 'def': 1} rel=P/M99787.lean topns=[('w387988.', 33)]
 5 P.M44924 topo=133 var=1 proj=2 indeg=47/47 decls=16 {'theorem': 13, 'def': 2, 'lemma': 1} rel=P/M44924.lean topns=[('w387988.w430892', 16)]
 6 P.M62182 topo=6 var=1 proj=1 indeg=45/45 decls=31 {'def': 31} rel=P/M62182.lean topns=[('w387988.', 31)]
 7 P.M60378 topo=140 var=1 proj=2 indeg=44/44 decls=19 {'theorem': 19} rel=P/M60378.lean topns=[('w387988.w430892', 19)]
 8 P.M48503 topo=139 var=1 proj=2 indeg=40/40 decls=28 {'def': 27, 'structure': 1} rel=P/M48503.lean topns=[('w387988.w430892', 28)]
 9 P.M31420 topo=7 var=1 proj=4 indeg=37/37 decls=32 {'def': 32} rel=P/M31420.lean topns=[('w387988.', 32)]
10 P.M01398 topo=9 var=3 proj=4 indeg=33/47 decls=21 {'def': 20, 'structure': 1} rel=P/M01398.lean topns=[('w387988.', 21)]
11 P.M66912 topo=11 var=1 proj=3 indeg=32/46 decls=11 {'def': 10, 'structure': 1} rel=P/M66912.lean topns=[('w387988.', 11)]
12 P.M09629 topo=129 var=2 proj=4 indeg=31/31 decls=23 {'def': 23} rel=P/M09629.lean topns=[('w387988.w897473', 23)]
13 P.M58766 topo=7 var=1 proj=1 indeg=31/31 decls=38 {'def': 38} rel=P/M58766.lean topns=[('w387988.w007212', 38)]
14 P.M40439 topo=11 var=1 proj=3 indeg=30/34 decls=2 {'structure': 1, 'def': 1} rel=P/M40439.lean topns=[('w387988.', 2)]
15 P.M46938 topo=127 var=1 proj=1 indeg=30/30 decls=50 {'def': 46, 'structure': 1, 'theorem': 3} rel=P/M46938.lean topns=[('w387988.w898504', 50)]
16 P.M95130 topo=3 var=1 proj=7 indeg=30/30 decls=48 {'def': 48} rel=P/M95130.lean topns=[('w387988.', 48)]
17 P.M22568 topo=4 var=1 proj=7 indeg=29/39 decls=53 {'def': 53} rel=P/M22568.lean topns=[('w387988.', 53)]
18 P.M65979 topo=4 var=1 proj=10 indeg=29/31 decls=11 {'lemma': 9, 'theorem': 2} rel=P/M65979.lean topns=[('w387988.', 11)]
19 P.M26446 topo=6 var=1 proj=1 indeg=26/26 decls=21 {'def': 21} rel=P/M26446.lean topns=[('w387988.', 21)]
20 P.M45519 topo=143 var=1 proj=2 indeg=26/26 decls=12 {'theorem': 11, 'def': 1} rel=P/M45519.lean topns=[('w387988.w430892', 12)]
21 P.M46548 topo=12 var=1 proj=1 indeg=26/26 decls=47 {'def': 43, 'theorem': 4} rel=P/M46548.lean topns=[('w387988.', 47)]
22 P.M73365 topo=10 var=1 proj=3 indeg=25/51 decls=3 {'def': 3} rel=P/M73365.lean topns=[('w387988.', 3)]
23 P.M44073 topo=3 var=1 proj=7 indeg=25/35 decls=61 {'def': 61} rel=P/M44073.lean topns=[('w387988.', 61)]
24 P.M47446 topo=5 var=2 proj=7 indeg=25/25 decls=17 {'lemma': 16, 'theorem': 1} rel=P/M47446.lean topns=[('w387988.', 17)]
25 P.M62941 topo=8 var=1 proj=1 indeg=24/24 decls=46 {'def': 46} rel=P/M62941.lean topns=[('w387988.w206840', 46)]
26 P.M99718 topo=127 var=1 proj=3 indeg=24/24 decls=29 {'def': 29} rel=P/M99718.lean topns=[('w387988.Integral', 29)]
27 P.M83014 topo=4 var=1 proj=2 indeg=23/29 decls=62 {'def': 55, 'theorem': 6, 'abbrev': 1} rel=P/M83014.lean topns=[('w387988.', 62)]
28 P.M15303 topo=128 var=1 proj=2 indeg=23/23 decls=37 {'def': 35, 'structure': 1, 'theorem': 1} rel=P/M15303.lean topns=[('w387988.w530595', 37)]
29 P.M11172 topo=140 var=1 proj=2 indeg=22/22 decls=30 {'def': 30} rel=P/M11172.lean topns=[('w387988.w430892', 30)]
30 P.M41487 topo=7 var=1 proj=1 indeg=22/22 decls=30 {'def': 30} rel=P/M41487.lean topns=[('w387988.w206840', 30)]
31 P.M57073 topo=140 var=1 proj=2 indeg=22/22 decls=17 {'theorem': 17} rel=P/M57073.lean topns=[('w387988.w430892', 17)]
32 P.M78254 topo=6 var=1 proj=5 indeg=22/22 decls=36 {'def': 36} rel=P/M78254.lean topns=[('w387988.', 36)]
33 P.M82260 topo=138 var=1 proj=2 indeg=22/22 decls=16 {'def': 16} rel=P/M82260.lean topns=[('w387988.w430892', 16)]
34 P.M10717 topo=10 var=1 proj=2 indeg=21/21 decls=29 {'def': 29} rel=P/M10717.lean topns=[('w387988.w875162', 29)]
35 P.M15260 topo=2 var=1 proj=12 indeg=21/21 decls=53 {'def': 45, 'theorem': 8} rel=P/M15260.lean topns=[('w387988.', 53)]
36 P.M20256 topo=6 var=1 proj=1 indeg=21/21 decls=32 {'def': 32} rel=P/M20256.lean topns=[('w387988.', 32)]
37 P.M38282 topo=125 var=1 proj=6 indeg=21/21 decls=37 {'def': 33, 'structure': 3, 'abbrev': 1} rel=P/M38282.lean topns=[('w387988.w897473', 37)]
38 P.M76318 topo=8 var=1 proj=1 indeg=21/21 decls=36 {'def': 36} rel=P/M76318.lean topns=[('w387988.w703637', 36)]
39 P.M82324 topo=7 var=1 proj=5 indeg=21/21 decls=24 {'def': 24} rel=P/M82324.lean topns=[('w387988.', 24)]
40 P.M62262 topo=8 var=1 proj=1 indeg=20/20 decls=36 {'def': 36} rel=P/M62262.lean topns=[('w387988.w206840', 36)]
41 P.M43155 topo=13 var=1 proj=3 indeg=19/23 decls=5 {'theorem': 5} rel=P/M43155.lean topns=[('w387988.', 5)]
42 P.M04861 topo=133 var=1 proj=2 indeg=19/19 decls=41 {'theorem': 35, 'def': 6} rel=P/M04861.lean topns=[('w387988.w430892', 41)]
43 P.M35595 topo=130 var=1 proj=3 indeg=19/19 decls=23 {'def': 23} rel=P/M35595.lean topns=[('w387988.w897473', 23)]
44 P.M37235 topo=142 var=1 proj=2 indeg=19/19 decls=31 {'def': 31} rel=P/M37235.lean topns=[('w387988.w430892', 31)]
45 P.M59692 topo=139 var=1 proj=2 indeg=19/19 decls=20 {'def': 19, 'structure': 1} rel=P/M59692.lean topns=[('w387988.w430892', 20)]
46 P.M71365 topo=132 var=1 proj=2 indeg=19/19 decls=8 {'theorem': 8} rel=P/M71365.lean topns=[('w387988.w607049', 8)]
47 P.M73293 topo=5 var=1 proj=4 indeg=19/19 decls=52 {'def': 52} rel=P/M73293.lean topns=[('w387988.', 52)]
48 P.M88671 topo=127 var=1 proj=2 indeg=19/19 decls=29 {'def': 29} rel=P/M88671.lean topns=[('w387988.w623502', 29)]
49 P.M22359 topo=6 var=2 proj=3 indeg=18/19 decls=29 {'def': 29} rel=P/M22359.lean topns=[('w387988.', 29)]
50 P.M15497 topo=8 var=1 proj=1 indeg=18/18 decls=35 {'def': 35} rel=P/M15497.lean topns=[('w387988.', 35)]
51 P.M61311 topo=6 var=1 proj=1 indeg=18/18 decls=30 {'def': 30} rel=P/M61311.lean topns=[('w387988.', 30)]
52 P.M78551 topo=0 var=1 proj=1 indeg=18/18 decls=23 {'lemma': 8, 'def': 3, 'theorem': 11, 'structure': 1} rel=P/M78551.lean topns=[('w387988.v752461', 23)]
53 P.M61091 topo=12 var=1 proj=3 indeg=17/40 decls=5 {'lemma': 3, 'theorem': 2} rel=P/M61091.lean topns=[('w387988.', 5)]
54 P.M22951 topo=8 var=1 proj=4 indeg=17/19 decls=24 {'def': 24} rel=P/M22951.lean topns=[('w387988.', 24)]
55 P.M16620 topo=4 var=1 proj=2 indeg=17/17 decls=8 {'def': 8} rel=P/M16620.lean topns=[('w387988.', 8)]
56 P.M38247 topo=8 var=1 proj=1 indeg=17/17 decls=28 {'def': 28} rel=P/M38247.lean topns=[('w387988.w007212', 28)]
57 P.M45620 topo=9 var=1 proj=2 indeg=17/17 decls=27 {'def': 27} rel=P/M45620.lean topns=[('w387988.w593100', 27)]
58 P.M49856 topo=10 var=1 proj=1 indeg=17/17 decls=21 {'def': 21} rel=P/M49856.lean topns=[('w387988.', 21)]
59 P.M53852 topo=24 var=1 proj=3 indeg=17/17 decls=13 {'theorem': 13} rel=P/M53852.lean topns=[('w387988.', 13)]
60 P.M61903 topo=7 var=1 proj=1 indeg=17/17 decls=25 {'def': 25} rel=P/M61903.lean topns=[('w387988.', 25)]


---

## Assistant

_Thinking:_



**Tool: shell**

**Input:**
```json
{
  "command": "python3 - << 'PY'\nimport sqlite3, collections\ncon=sqlite3.connect('index/repo.sqlite'); con.row_factory=sqlite3.Row\nmodset={r[0] for r in con.execute(\"SELECT module FROM modules\")}\nedges=set(); ev=collections.Counter()\nfor s,d in con.execute(\"SELECT src_module,dst_module FROM imports\"):\n    ev[(s,d)]+=1\n    if d in modset: edges.add((s,d))\ndefining={}\nfor root in ('w357961','w387988','w439130','w920300','Q'):\n    if root=='Q':\n        defining[root]={r[0] for r in con.execute(\"SELECT module FROM modules WHERE layer='Q'\")}\n    else:\n        defining[root]={r[0] for r in con.execute(\"SELECT DISTINCT defined_in_module FROM declarations WHERE enclosing_namespace=? OR enclosing_namespace LIKE ?\", (root, root+'.%'))}\ndef declroot(m):\n    # canonical ns labels\n    r=con.execute(\"SELECT enclosing_namespace FROM declarations WHERE defined_in_module=? ORDER BY enclosing_namespace LIMIT 1\",(m,)).fetchone()\n    return r[0] if r else ''\n# boundary: dst in core, src in w439130/w920300 defining\nfor srcroot in ('w439130','w920300'):\n    for dstroot in ('w357961','w387988'):\n        cnt=collections.Counter(); dsts=set()\n        for s,d in edges:\n            if s in defining[srcroot] and d in defining[dstroot]:\n                cnt[d]+=1; dsts.add(d)\n        print(f\"\\n{srcroot} -> {dstroot}: distinct dst modules {len(dsts)}, distinct src modules {len({s for s,d in edges if s in defining[srcroot] and d in defining[dstroot]})}, top dst by #src importers:\")\n        minfo={r['module']:r for r in con.execute(\"SELECT * FROM modules\")}\n        for m,c in cnt.most_common(25):\n            mm=minfo[m]\n            nss=collections.Counter(r[0] for r in con.execute(\"SELECT enclosing_namespace FROM declarations WHERE defined_in_module=? AND defined_in_sha256=?\", (m, mm['canonical_sha'])))\n            print(f\"  {m} importers={c} topo={mm['topo_layer']} proj={bin(mm['project_mask']).count('1')} declns={nss.most_common(2)}\")\n# reverse: core -> w439130/w920300 ?\nfor srcroot in ('w357961','w387988'):\n    for dstroot in ('w439130','w920300'):\n        pairs=[(s,d) for s,d in edges if s in defining[srcroot] and d in defining[dstroot]]\n        print(f\"\\n{srcroot} -> {dstroot}: edges distinct {len(set(pairs))} srcmods {len({s for s,d in pairs})} dstmods {len({d for s,d in pairs})}\")\n# core -> Q and Q -> core\nfor srcroot,dstroot in [('w357961','Q'),('w387988','Q'),('Q','w357961'),('Q','w387988')]:\n    pairs=[(s,d) for s,d in edges if s in defining[srcroot] and d in defining[dstroot]]\n    print(f\"{srcroot} -> {dstroot}: distinct edges {len(set(pairs))} src {len({s for s,d in pairs})} dst {len({d for s,d in pairs})}\")\n    dc=collections.Counter(d for s,d in pairs)\n    print(\"  top dst:\", dc.most_common(15))\n    sc=collections.Counter(s for s,d in pairs)\n    print(\"  top src:\", sc.most_common(10))\nprint(\"\\n=== w357961 classes ===\")\nseen=set()\nfor r in con.execute(\"SELECT DISTINCT full_name, kind, defined_in_relpath, line_no, signature FROM declarations WHERE kind='class' AND (enclosing_namespace='w357961' OR enclosing_namespace LIKE 'w357961.%') ORDER BY full_name\"):\n    print(r['full_name'], r['defined_in_relpath'], r['line_no'], \"::\", r['signature'][:300])\nprint(\"\\n=== w387988 classes ===\")\nfor r in con.execute(\"SELECT DISTINCT full_name, kind, defined_in_relpath, line_no, signature FROM declarations WHERE kind='class' AND (enclosing_namespace='w387988' OR enclosing_namespace LIKE 'w387988.%') ORDER BY full_name\"):\n    print(r['full_name'], r['defined_in_relpath'], r['line_no'], \"::\", r['signature'][:300])\nprint(\"\\n=== w357961 inductives distinct ===\")\nfor r in con.execute(\"SELECT DISTINCT full_name, defined_in_relpath, signature FROM declarations WHERE kind='inductive' AND (enclosing_namespace='w357961' OR enclosing_namespace LIKE 'w357961.%') ORDER BY full_name\"):\n    print(r['full_name'], r['defined_in_relpath'], \"::\", r['signature'][:200])\nprint(\"\\n=== w387988 inductives distinct ===\")\nfor r in con.execute(\"SELECT DISTINCT full_name, defined_in_relpath, signature FROM declarations WHERE kind='inductive' AND (enclosing_namespace='w387988' OR enclosing_namespace LIKE 'w387988.%') ORDER BY full_name\"):\n    print(r['full_name'], r['defined_in_relpath'], \"::\", r['signature'][:200])\nPY"
}
```


w439130 -> w357961: distinct dst modules 255, distinct src modules 394, top dst by #src importers:
  P.M28137 importers=45 topo=9 proj=14 declns=[('w357961.w560388.w846893', 67)]
  P.M44118 importers=41 topo=8 proj=14 declns=[('w357961.w560388.w846893', 42)]
  P.M14500 importers=33 topo=6 proj=14 declns=[('w357961.w560388.w846893.w711854', 6)]
  P.M81211 importers=30 topo=10 proj=14 declns=[('w357961.w560388.w846893.w270500', 25)]
  P.M88122 importers=27 topo=19 proj=15 declns=[('w357961.w560912', 12)]
  P.M10674 importers=22 topo=15 proj=15 declns=[('w357961.w903466', 48)]
  P.M58801 importers=21 topo=18 proj=14 declns=[('w357961.w560388.w846893', 14)]
  P.M04901 importers=17 topo=11 proj=14 declns=[('w357961.w560388.w846893.w600693', 15)]
  P.M67784 importers=15 topo=124 proj=14 declns=[('w357961.w560388.w846893.w360855', 21)]
  P.M78089 importers=14 topo=70 proj=15 declns=[('w357961.v746865', 42)]
  P.M11882 importers=12 topo=78 proj=15 declns=[('w357961.w075803.w352097', 14)]
  P.M99878 importers=11 topo=17 proj=15 declns=[('w357961.w560912', 24)]
  P.M42316 importers=11 topo=0 proj=14 declns=[('w357961.w560388.w846893.w360855', 8)]
  P.M80197 importers=9 topo=165 proj=15 declns=[('w357961.w080701.w551233', 19)]
  P.M08473 importers=9 topo=17 proj=14 declns=[('w357961.w560388.w846893.w846084', 16)]
  P.M34780 importers=8 topo=121 proj=14 declns=[('w357961.w560388.w846893.w295993', 18)]
  P.M11504 importers=7 topo=187 proj=15 declns=[('w357961.w560388', 13)]
  P.M81492 importers=7 topo=121 proj=14 declns=[('w357961.w560388.w846893.w270500', 32)]
  P.M39212 importers=7 topo=0 proj=15 declns=[('w357961', 1)]
  P.M78307 importers=7 topo=76 proj=14 declns=[('w357961.w927660', 11)]
  P.M19582 importers=7 topo=10 proj=14 declns=[('w357961.w560388.w846893', 20)]
  P.M27266 importers=6 topo=83 proj=15 declns=[('w357961', 4)]
  P.M60024 importers=6 topo=55 proj=15 declns=[('w357961.w075803.w913560', 46), ('w357961.w075803', 21)]
  P.M65838 importers=6 topo=26 proj=15 declns=[('w357961.w560912', 7), ('w357961', 1)]
  P.M26108 importers=6 topo=53 proj=15 declns=[('w357961.w080701.w046331', 18)]

w439130 -> w387988: distinct dst modules 344, distinct src modules 103, top dst by #src importers:
  P.M31420 importers=9 topo=7 proj=4 declns=[('w387988', 32)]
  P.M52362 importers=7 topo=123 proj=6 declns=[('w387988.w897473', 15)]
  P.M12838 importers=6 topo=126 proj=6 declns=[('w387988.w897473.w260052', 17), ('w387988.w897473', 1)]
  P.M65979 importers=6 topo=4 proj=10 declns=[('w387988', 11)]
  P.M06321 importers=5 topo=127 proj=6 declns=[('w387988.w897473.w187995', 10), ('w387988.w897473', 1)]
  P.M09985 importers=5 topo=127 proj=6 declns=[('w387988.w897473.w861408', 9), ('w387988.w897473', 1)]
  P.M29282 importers=4 topo=8 proj=1 declns=[('w387988.w890344', 12), ('w387988', 1)]
  P.M99787 importers=4 topo=3 proj=11 declns=[('w387988', 33)]
  P.M35897 importers=4 topo=126 proj=5 declns=[('w387988.w897473.w494505', 5), ('w387988.w897473', 1)]
  P.M29757 importers=4 topo=3 proj=1 declns=[('w387988', 70)]
  P.M08280 importers=3 topo=143 proj=2 declns=[('w387988.w430892', 1)]
  P.M24059 importers=3 topo=143 proj=2 declns=[('w387988.w430892.w578328', 3), ('w387988.w430892', 1)]
  P.M95130 importers=3 topo=3 proj=7 declns=[('w387988', 48)]
  P.M46960 importers=3 topo=130 proj=4 declns=[('w387988.w897473.w302933', 11), ('w387988.w897473', 1)]
  P.M75014 importers=3 topo=5 proj=1 declns=[('w387988', 41)]
  P.M80944 importers=3 topo=126 proj=4 declns=[('w387988.w897473.w022811', 19), ('w387988.w897473', 1)]
  P.M05909 importers=3 topo=3 proj=6 declns=[('w387988', 30)]
  P.M02597 importers=3 topo=10 proj=2 declns=[('w387988', 14)]
  P.M85613 importers=2 topo=11 proj=3 declns=[('w387988.w037496', 4), ('w387988', 1)]
  P.M31266 importers=2 topo=8 proj=4 declns=[('w387988', 15)]
  P.M55179 importers=2 topo=8 proj=1 declns=[('w387988.w026628', 7), ('w387988', 1)]
  P.M69214 importers=2 topo=2 proj=2 declns=[('w387988', 24)]
  P.M32285 importers=2 topo=8 proj=3 declns=[('w387988.w884543', 50), ('w387988', 1)]
  P.M67976 importers=2 topo=132 proj=2 declns=[('w387988.w623502', 8)]
  P.M41573 importers=2 topo=12 proj=2 declns=[('w387988.w593100', 10)]

w920300 -> w357961: distinct dst modules 319, distinct src modules 737, top dst by #src importers:
  P.M74183 importers=146 topo=47 proj=15 declns=[('w357961.w080701', 13), ('w357961.w080701.w063112', 11)]
  P.M10674 importers=122 topo=15 proj=15 declns=[('w357961.w903466', 48)]
  P.M62551 importers=97 topo=62 proj=15 declns=[('w357961.w080701', 39)]
  P.M68071 importers=73 topo=57 proj=15 declns=[('w357961.w080701', 21)]
  P.M89781 importers=66 topo=93 proj=15 declns=[('w357961.w080701', 15), ('w357961.w080701.IsRat', 7)]
  P.M88122 importers=62 topo=19 proj=15 declns=[('w357961.w560912', 12)]
  P.M28661 importers=60 topo=55 proj=15 declns=[('w357961.w080701', 91)]
  P.M65867 importers=59 topo=17 proj=15 declns=[('w357961.w903466', 3)]
  P.M21443 importers=57 topo=175 proj=15 declns=[('w357961.w560388', 3)]
  P.M27881 importers=56 topo=38 proj=15 declns=[('w357961.w075803.w593988', 17), ('w357961.w075803', 13)]
  P.M22305 importers=52 topo=59 proj=15 declns=[('w357961.w080701', 6)]
  P.M26091 importers=46 topo=146 proj=15 declns=[('w357961.w080701', 17), ('w357961.w080701.w439512', 11)]
  P.M70893 importers=45 topo=49 proj=15 declns=[('w357961.w080701.w063112', 16), ('w357961.w080701', 10)]
  P.M50030 importers=38 topo=66 proj=15 declns=[('w357961.w080701.w352282', 29)]
  P.M71103 importers=38 topo=18 proj=15 declns=[('w357961.w560912', 34)]
  P.M07097 importers=37 topo=60 proj=15 declns=[('w357961.w904492.v999155', 17), ('w357961.w904492', 7)]
  P.M99878 importers=37 topo=17 proj=15 declns=[('w357961.w560912', 24)]
  P.M01722 importers=33 topo=53 proj=15 declns=[('w357961.w080701.v724198', 27)]
  P.M73837 importers=33 topo=128 proj=15 declns=[('w357961.w080701.v887503', 14), ('w357961.w080701.v887503.w885911', 5)]
  P.M94734 importers=32 topo=95 proj=15 declns=[('w357961.w080701.v155653', 11)]
  P.M14974 importers=31 topo=68 proj=15 declns=[('w357961.w080701.w849039', 29), ('w357961.w080701', 1)]
  P.M81169 importers=31 topo=63 proj=15 declns=[('w357961.w080701.w368836', 19)]
  P.M88747 importers=31 topo=59 proj=15 declns=[('w357961.w080701', 19), ('w357961.w080701.w036615', 17)]
  P.M59184 importers=31 topo=124 proj=15 declns=[('w357961.w080701.w181844', 23)]
  P.M94378 importers=31 topo=126 proj=15 declns=[('w357961.w080701', 18)]

w920300 -> w387988: distinct dst modules 0, distinct src modules 0, top dst by #src importers:

w357961 -> w439130: edges distinct 69 srcmods 69 dstmods 3

w357961 -> w920300: edges distinct 0 srcmods 0 dstmods 0

w387988 -> w439130: edges distinct 467 srcmods 260 dstmods 196

w387988 -> w920300: edges distinct 0 srcmods 0 dstmods 0
w357961 -> Q: distinct edges 19 src 17 dst 15
  top dst: [('Q.M62093', 2), ('Q.M09019', 2), ('Q.M63779', 2), ('Q.M29380', 2), ('Q.M64183', 1), ('Q.M87013', 1), ('Q.M58372', 1), ('Q.M85062', 1), ('Q.M63675', 1), ('Q.M92097', 1), ('Q.M97701', 1), ('Q.M19235', 1), ('Q.M15507', 1), ('Q.M54411', 1), ('Q.M82482', 1)]
  top src: [('P.M74047', 2), ('P.M16865', 2), ('P.M60759', 1), ('P.M71847', 1), ('P.M16175', 1), ('P.M20026', 1), ('P.M67856', 1), ('P.M90144', 1), ('P.M64093', 1), ('P.M37047', 1)]
w387988 -> Q: distinct edges 0 src 0 dst 0
  top dst: []
  top src: []
Q -> w357961: distinct edges 0 src 0 dst 0
  top dst: []
  top src: []
Q -> w387988: distinct edges 0 src 0 dst 0
  top dst: []
  top src: []

=== w357961 classes ===
w357961.v767560 P/M44698.lean 13 :: class v767560 (X : Type*) [MetricSpace X] : Prop extends CompleteSpace X where w323410 : ∀ x y : X, ∃ m : X, ∀ z, dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4
w357961.v810778.Val P/M77116.lean 15 :: class Val where a : ℕ w229600 : Type [fin : Fintype w229600] var : w229600 → ℕ φ : w229600 → (Fin a → F) → SignType × ℤ attribute [instance] Val.fin
w357961.w058570.IsDense P/M79179.lean 13 :: class w058570.IsDense {K : Type} [Field K] (W : w058570 K) : Prop where dense : ∀ (ι : Type) [Fintype ι], W.M.w056596 W.v160903 ι = Set.univ w641148 : ∃ α : K, α ≠ 0 ∧ α ≠ 1
w357961.w075803.w593988 P/M27881.lean 12 :: class w593988 (X : Type*) extends MetricSpace X, Zero X, MulAction ℝ≥0 X where box : X → X → X w530770 : X → X → ℝ w044525 : ∀ x y, w530770 x y = w530770 y x w375710 : ∀ x y, dist x y ^ 2 = w530770 x x + w530770 y y - 2 * w530770 x y zero_smul' : ∀ x : X, (0 : ℝ≥0) • x = 0 w335579 : ∀ (t : ℝ≥0) x y,
w357961.w529494 P/M01175.lean 33 :: class w529494 (L : Type*) [Lattice L] extends w919496 L where rank : ℝ shift : ℝ → L ≃o L shift_add : ∀ s t a, shift (s + t) a = shift s (shift t a) w439090 : ∀ s a, val (shift s a) = val a + s * rank base : L w823633 : val base = 0 w944690 : ∀ s, 0 ≤ s → base ≤ shift s base
w357961.w694147 P/M01175.lean 29 :: class w694147 (L : Type*) extends CompleteLattice L, w919496 L where val_bot : val (⊥ : L) = 0
w357961.w855532 P/M64137.lean 13 :: class w855532 (N : Type) where size : N → ℕ two_le : ∀ n, 2 ≤ size n
w357961.w903466 P/M70436.lean 13 :: class w903466 (X : Type*) [MetricSpace X] extends Zero X, MulAction ℝ≥0 X where zero_smul' : ∀ x : X, (0 : ℝ≥0) • x = 0 w889043 : ∀ (a : ℝ≥0) (x y : X), dist (a • x) (a • y) = a * dist x y w373261 : ∀ (a b : ℝ≥0) (x : X), dist (a • x) (b • x) = |(a:ℝ) - b| * dist x 0
w357961.w919496 P/M01175.lean 13 :: class w919496 (L : Type*) [Lattice L] where val : L → ℝ w391512 : ∀ a b, val (a ⊔ b) + val (a ⊓ b) = val a + val b strict : StrictMono val up : ∀ a : ℕ → L, Monotone a → BddAbove (Set.range fun n => val (a n)) → ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => val (a n)) atTop (𝓝 (val b)) down : ∀ a : ℕ → L,

=== w387988 classes ===

=== w357961 inductives distinct ===
w357961.v174784.v776857 P/M51586.lean :: inductive v776857 {M : w322504.{0} ℚ} (B : Set (M.Sub Unit)) : ∀ (ι : Type) [Fintype ι], M.Sub ι → Prop
w357961.v174784.w142066.w651222 P/M39054.lean :: inductive w651222 (L : Type) : Type
w357961.v174784.w229177.v645707 P/M14708.lean :: inductive v645707 : ρ.Sub μ → ρ'.Sub μ → Prop
w357961.v174784.w229177.w897359 P/M14708.lean :: inductive w897359 : ρ.Sub ν → ρ'.Sub ν → Prop
w357961.v174784.w256928.w003027 P/M84136.lean :: inductive w003027 (ρ : w256928 r) (ρ' : w256928 r') {w568087 : Type} [Fintype w568087] (b₀ : w568087 → R) : ∀ (ι : Type) [Fintype ι], ρ.Sub ι → ρ'.Sub ι → Prop
w357961.v412880.v425721 P/M73617.lean :: private inductive v425721 (P : Type) : Type
w357961.v746865.w332342 P/M56815.lean :: inductive w332342 : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → (ι → ℝ) → (ι → ℕ) → ℝ≥0∞ → ℝ → Prop
w357961.v747052.v968609 P/M52415.lean :: inductive v968609 (𝒰 : Set (M.Sub Unit)) : ∀ (ι : Type) [Fintype ι], M.Sub ι → Prop
w357961.v982146.v973332 P/M11853.lean :: inductive v973332 (M : v747052.{u} R) : Type u
w357961.w075803.v921748 P/M68977.lean :: inductive v921748
w357961.w080701.Span P/M02210.lean :: inductive Span (S : M.F → M.F → Prop) : M.F → M.F → Prop
w357961.w080701.Top.w745122 P/M04517.lean :: inductive w745122 : w467740 p → M.F → Prop
w357961.w080701.w326995.v114051 P/M33747.lean :: inductive v114051 : Type
w357961.w080701.w631581.v208099 P/M43126.lean :: inductive v208099 : v287062 a → H → Prop
w357961.w080701.w695525.v893965 P/M68587.lean :: inductive v893965 (T : ∀ l : Λ, v501792 D n η l) (E : w131897 → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
w357961.w534253.w357961.w080701.w695525.v893965 P/M80103.lean :: inductive v893965 (T : ∀ l : Λ, v501792 D n η l) (E : w131897 → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
w357961.w534253.w357961.w560388.Cone P/M47776.lean :: inductive Cone {L : Type} [w694147 L] (gen : Set (w560912 L)) : w560912 L → Prop
w357961.w534253.w357961.w560388.w558297.v893965 P/M18411.lean :: inductive v893965 (D : v873289 W) (E : w131897 → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
w357961.w534253.w357961.w560388.w911996.v893965 P/M57676.lean :: private inductive v893965 (S : w911996 D) (n : ℕ) (E : w131897 → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
w357961.w560388.Cone P/M30832.lean :: inductive Cone {L : Type} [w694147 L] (gen : Set (w560912 L)) : w560912 L → Prop
w357961.w560388.w558297.v893965 P/M75256.lean :: inductive v893965 (D : v873289 W) (E : w131897 → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
w357961.w560388.w667447 P/M41727.lean :: inductive w667447 (V : Type)
w357961.w560388.w689164 P/M41727.lean :: inductive w689164 (α : Type)
w357961.w560388.w911996.v893965 P/M82133.lean :: private inductive v893965 (S : w911996 D) (n : ℕ) (E : w131897 → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
w357961.w756613 P/M90956.lean :: inductive w756613 (R : Type) [CommRing R] (A : Type) : ∀ (ι : Type) [Fintype ι], Type 1
w357961.w773256.w916145 P/M65603.lean :: inductive w916145 (A : v746865) : (v463352 A →₀ ℤ) → ℝ → Prop
w357961.w801853 P/M90956.lean :: inductive w801853 (R : Type) [CommRing R] (A : Type) : ∀ (ι : Type) [Fintype ι], Type 1
w357961.w904492.w151658.w250793 P/M13905.lean :: inductive w250793 : K[X] → ℕ → Prop

=== w387988 inductives distinct ===
w387988.w007212.w594332 P/M72228.lean :: inductive w594332 where
w387988.w477102 P/M33931.lean :: inductive w477102 : ℕ → Type
w387988.w880666 P/M33931.lean :: inductive w880666 : ℕ → Type
w387988.w897473.w466848.w997197 P/M51891.lean :: inductive w997197 (z : v294081 L F) (gen : ℕ → Set L) : ℕ → ℕ → L → Prop
w387988.w897473.w730643 P/M85351.lean :: private inductive w730643 (S : v100803 R M L) (wt : J → M → ℤ) : (M → ℤ) → ℝ → ℕ → MvPolynomial J R → Prop


---

## Assistant

_Thinking:_

Analyzing Lean module import edges to explain rare direct Q usage in w357961 despite transitive re-exports via core P hubs.

_Thinking:_

Extending analysis to primary module labels and mixed-file overlap to resolve apparent import cycles.

_Thinking:_

Designing dump_core with primary-label clustering, hub selection, and boundary edges while documenting definitions.

Boundary picture emerging: project-zeros leans heavily on w357961, never on w387988; direct Q imports from core-defining modules are surprisingly rare. Checking mixed-module overlap before fixing dump definitions.

**Tool: shell**

**Input:**
```json
{
  "command": "python3 - << 'PY'\nimport sqlite3, collections\ncon=sqlite3.connect('index/repo.sqlite'); con.row_factory=sqlite3.Row\ndefining={}\nfor root in ('w357961','w387988','w439130','w920300'):\n    defining[root]={r[0] for r in con.execute(\"SELECT DISTINCT defined_in_module FROM declarations WHERE enclosing_namespace=? OR enclosing_namespace LIKE ?\", (root, root+'.%'))}\nroots=list(defining)\nfor a in roots:\n    for b in roots:\n        if a<b: print(a,b,\"overlap modules\", len(defining[a]&defining[b]))\n# primary cluster by canonical decls majority root\nminfo={r['module']:r for r in con.execute(\"SELECT * FROM modules\")}\nprimary={}\nfor m,mm in minfo.items():\n    rows=[r[0] for r in con.execute(\"SELECT enclosing_namespace FROM declarations WHERE defined_in_module=? AND defined_in_sha256=?\", (m, mm['canonical_sha']))]\n    if not rows: primary[m]='(none)'; continue\n    def rootof(ns):\n        return ns.split('.')[0] if ns else '(root)'\n    c=collections.Counter(rootof(x) for x in rows)\n    primary[m]=c.most_common(1)[0][0]\nprint(\"primary root counts:\", collections.Counter(primary.values()).most_common(20))\n# w357961 functional: decls directly under root (enclosing == root)\nfor root in ('w357961','w387988'):\n    print(f\"\\n{root} root-level (enclosing==root) kinds distinct full:\")\n    rows=list(con.execute(\"SELECT kind, COUNT(DISTINCT full_name) FROM declarations WHERE enclosing_namespace=? GROUP BY kind\", (root,)))\n    print(rows)\n    # depth2 clusters canonical primary? count modules primary depth2\n# direct imports: core-defining modules import what layers?\nedges=set()\nmodset=set(minfo)\nfor s,d in con.execute(\"SELECT src_module,dst_module FROM imports\"):\n    if d in modset: edges.add((s,d))\nfor root in ('w357961','w387988'):\n    dstlayer=collections.Counter()\n    for s,d in edges:\n        if primary.get(s)==root:\n            dstlayer[primary.get(d,'(none)')]+=1\n    print(root, \"primary-src -> primary-dst distinct edges:\", dstlayer.most_common())\nfor root in ('w439130','w920300'):\n    dstlayer=collections.Counter()\n    for s,d in edges:\n        if primary.get(s)==root:\n            dstlayer[primary.get(d,'(none)')]+=1\n    print(root, \"primary-src -> :\", dstlayer.most_common())\nPY"
}
```

w357961 w387988 overlap modules 0
w357961 w439130 overlap modules 0
w357961 w920300 overlap modules 0
w387988 w439130 overlap modules 1
w387988 w920300 overlap modules 0
w439130 w920300 overlap modules 0
primary root counts: [('w439130', 13556), ('w387988', 3215), ('w920300', 2663), ('w581521', 2512), ('w357961', 2268), ('w883580', 1695), ('w403962', 1180), ('w675311', 943), ('w399838', 715), ('w595962', 715), ('w947660', 492), ('w810138', 435), ('w228282', 431), ('v648205', 429), ('w258468', 348), ('w341306', 284), ('(root)', 230), ('w803620', 210), ('w733392', 199), ('w175273', 192)]

w357961 root-level (enclosing==root) kinds distinct full:
[<sqlite3.Row object at 0x104747df0>, <sqlite3.Row object at 0x104747730>, <sqlite3.Row object at 0x104747eb0>, <sqlite3.Row object at 0x104747a00>, <sqlite3.Row object at 0x104747c70>, <sqlite3.Row object at 0x104747f40>, <sqlite3.Row object at 0x104747f70>]

w387988 root-level (enclosing==root) kinds distinct full:
[<sqlite3.Row object at 0x1047465f0>, <sqlite3.Row object at 0x104746590>, <sqlite3.Row object at 0x104746bf0>, <sqlite3.Row object at 0x104746bc0>, <sqlite3.Row object at 0x104746620>, <sqlite3.Row object at 0x104746a10>, <sqlite3.Row object at 0x1047466e0>]
w357961 primary-src -> primary-dst distinct edges: [('w357961', 4936), ('(none)', 118), ('w439130', 69), ('w552359', 7), ('w548559', 7), ('w451774', 1), ('w983227', 1), ('w933934', 1), ('v921748', 1), ('Comp', 1)]
w387988 primary-src -> primary-dst distinct edges: [('w387988', 6749), ('w439130', 459), ('w351061', 19), ('ModularForm', 17), ('(none)', 15), ('MvPolynomial', 12), ('w114769', 3), ('w243448', 3), ('w403962', 3), ('(root)', 3), ('w017667', 2), ('w862880', 1), ('UpperHalfPlane', 1)]
w439130 primary-src -> : [('w439130', 31808), ('w357961', 831), ('w387988', 402), ('w351061', 89), ('w548559', 73), ('w403962', 66), ('w595962', 60), ('(none)', 46), ('w258468', 44), ('w655421', 42), ('w729997', 18), ('w630365', 9), ('w563048', 9), ('w313156', 9), ('(root)', 8), ('w123946', 6), ('w277889', 5), ('w947660', 5), ('w606751', 4), ('w702762', 4), ('w733392', 3), ('w357067', 3), ('w814108', 3), ('w823596', 2), ('v790910', 2), ('w000636', 2), ('Polynomial', 1), ('w803620', 1), ('w848704', 1), ('IsRegularLocalRing', 1)]
w920300 primary-src -> : [('w920300', 8376), ('w357961', 2723), ('w883580', 1933), ('(none)', 34), ('v648205', 3)]


---

## Assistant

_Thinking:_

Analyzing Lean 4 module import dependencies and transitive availability of Q symbols from w357961.

_Thinking:_

Defining deterministic TSV and markdown outputs for core module hubs and import boundaries.

Primary-cluster partition is clean (almost no mixed modules), so the graph definitions are sound. Writing `tools/dump_core.py` now.

**Tool: write**

**Input:**
```json
{
  "path": "tools/dump_core.py",
  "content": "#!/usr/bin/env python3\n\"\"\"Dump Phase-3 core structure for w357961 and w387988 from index/repo.sqlite.\n\nRead-only with respect to Arithmetic/ and to maps/.  Definitions (all\ndeterministic; no timestamps in outputs):\n\n* A module *defines* root R if some declaration (any variant) has\n  enclosing_namespace == R or under R.  This reproduces the 2,268 /\n  3,215 module counts in index/top_modules.md.\n* A module's *primary cluster* (depth <= 3) is the majorityvote, over its\n  canonical-variant declarations, of the depth<=3 prefix of the enclosing\n  namespace (root-only declarations vote for the root itself; ties broken\n  lexicographically).  Modules with no canonical declarations are \"(none)\".\n  Q modules use the same rule on their (obfuscated) Q namespaces.\n* The union module graph has one edge src->dst per distinct\n  (src_module, dst_module) import pair over all variants with an internal\n  dst.  In-degree = number of distinct src modules.\n* Sub-namespace edges aggregate that graph by primary depth<=3 cluster of\n  src and dst, keeping only edges touching a w357961/w387988 cluster.\n* Hubs: top 100 modules defining each root, by (indegree, variant-import\n  rows, module).\n* Boundary: dst modules defining a core root, ranked by the number of\n  distinct primary-w439130 (resp. primary-w920300) src modules importing\n  them.  Primary (not defining-any) consumers avoid double counting the\n  (near-empty) mixed-module overlap.\n* Declaration extracts use the canonical variant (modules.canonical_sha),\n  deduplicated by full_name < relpath, first by line.\n* Q usage per selected module: direct Q imports (union graph), transitive\n  Q-module count (BFS on the union graph), and obfuscated leaves occurring\n  in its canonical signatures that maps/symbols.json already names from Q.\n\nOutputs in index/: core_dump.md, core_subnamespaces.tsv, core_edges.tsv,\ncore_hubs.tsv, core_boundary.tsv, core_declarations.tsv,\ncore_exported_signatures.tsv, core_q_usage.tsv.\n\"\"\"\nfrom __future__ import annotations\n\nimport json\nimport re\nimport sqlite3\nimport sys\nfrom collections import Counter, defaultdict, deque\nfrom pathlib import Path\n\nROOT = Path(__file__).resolve().parent.parent\nINDEX = ROOT / \"index\"\nMAPS = ROOT / \"maps\"\nDB_PATH = INDEX / \"repo.sqlite\"\nCORE_ROOTS = (\"w357961\", \"w387988\")\nCONSUMER_ROOTS = (\"w439130\", \"w920300\")\nOBF_RE = re.compile(r\"\\b[vw]\\d{6}\\b\")\nQ_NS_PREFIXES = (\"w552359\", \"w548559\", \"v921748\", \"w933934\", \"w451774\", \"w983227\", \"Comp\", \"W\")\n\n\ndef depth3(ns: str) -> str:\n    if not ns:\n        return \"(root)\"\n    parts = ns.split(\".\")\n    return \".\".join(parts[:3])\n\n\ndef root_of(cluster: str) -> str:\n    return cluster.split(\".\")[0]\n\n\ndef main() -> int:\n    if not DB_PATH.exists():\n        print(\"error: index/repo.sqlite missing; run tools/build_index.py first\", file=sys.stderr)\n        return 1\n    con = sqlite3.connect(DB_PATH)\n    con.row_factory = sqlite3.Row\n\n    modules = {}  # module -> row dict\n    for r in con.execute(\"SELECT module, relpath, layer, n_variants, project_mask, canonical_sha, topo_layer FROM modules\"):\n        modules[r[\"module\"]] = dict(r)\n    modset = set(modules)\n\n    # canonical declarations per module\n    can_decls = defaultdict(list)  # module -> list of dicts\n    for r in con.execute(\n        \"SELECT full_name, decl_name, base_name, kind, enclosing_namespace, defined_in_relpath, \"\n        \"defined_in_module, line_no, signature FROM declarations\"\n    ):\n        mm = modules.get(r[\"defined_in_module\"])\n        if mm and mm[\"canonical_sha\"] == con.execute(\n            \"SELECT 1 FROM modules WHERE module=? AND canonical_sha=?\", (r[\"defined_in_module\"], r[\"defined_in_sha256\"])\n        ).fetchone():\n            can_decls[r[\"defined_in_module\"]].append(dict(r))\n    # The subquery above is O(n^2) risk-free only because the PK index on\n    # modules(module) keeps it cheap; simpler: rebuild by sha map.\n    sha_of = {m: mm[\"canonical_sha\"] for m, mm in modules.items()}\n    can_decls = defaultdict(list)\n    for r in con.execute(\n        \"SELECT d.full_name, d.decl_name, d.base_name, d.kind, d.enclosing_namespace, \"\n        \"d.defined_in_relpath, d.defined_in_module, d.line_no, d.signature, d.defined_in_sha256 \"\n        \"FROM declarations d\"\n    ):\n        if sha_of.get(r[\"defined_in_module\"]) == r[\"defined_in_sha256\"]:\n            can_decls[r[\"defined_in_module\"]].append({k: r[k] for k in r.keys() if k != \"defined_in_sha256\"})\n    for m in can_decls:\n        can_decls[m].sort(key=lambda d: (d[\"defined_in_relpath\"], d[\"line_no\"], d[\"full_name\"]))\n\n    # representative project per (relpath, canonical sha)\n    rep_project = {}\n    for relpath, sha, project in con.execute(\"SELECT relpath, sha256, project FROM files ORDER BY project\"):\n        rep_project.setdefault((relpath, sha), project)\n\n    # primary cluster per module (majority vote, lexicographic tie-break)\n    primary = {}\n    for m, mm in modules.items():\n        votes = Counter(depth3(d[\"enclosing_namespace\"]) for d in can_decls.get(m, []))\n        if votes:\n            top = max(votes.values())\n            primary[m] = sorted(k for k, v in votes.items() if v == top)[0]\n        else:\n            primary[m] = \"(none)\"\n\n    # defining sets (any variant) per root\n    defining = {}\n    for root in CORE_ROOTS + CONSUMER_ROOTS:\n        defining[root] = {\n            r[0] for r in con.execute(\n                \"SELECT DISTINCT defined_in_module FROM declarations \"\n                \"WHERE enclosing_namespace=? OR enclosing_namespace LIKE ?\",\n                (root, root + \".%\"),\n            )\n        }\n\n    # union graph + indegrees\n    edges = set()\n    indeg_variant = Counter()\n    for src, dst in con.execute(\"SELECT src_module, dst_module FROM imports\"):\n        indeg_variant[dst] += 1\n        if dst in modset:\n            edges.add((src, dst))\n    indeg = Counter(d for _, d in edges)\n    graph = defaultdict(set)\n    for s, d in edges:\n        graph[s].add(d)\n\n    # ---- subnamespaces depth<=3 (canonical decls, dedup by full+relpath) ----\n    ns_rows = []\n    ns_decl_kinds = defaultdict(Counter)\n    seen_decl = set()\n    for m in sorted(can_decls):\n        for d in can_decls[m]:\n            key = (d[\"full_name\"], d[\"defined_in_relpath\"])\n            if key in seen_decl:\n                continue\n            seen_decl.add(key)\n            enc = d[\"enclosing_namespace\"]\n            if not (enc == \"\" or any(enc == r or enc.startswith(r + \".\") for r in CORE_ROOTS)):\n                continue\n            for i in range(1, min(3, len(enc.split(\".\"))) + 1) if enc else []:\n                ns_decl_kinds[\".\".join(enc.split(\".\")[:i])][d[\"kind\"]] += 1\n    all_ns = set()\n    for m, ds in can_decls.items():\n        for d in ds:\n            enc = d[\"enclosing_namespace\"]\n            if enc and any(enc == r or enc.startswith(r + \".\") for r in CORE_ROOTS):\n                parts = enc.split(\".\")\n                for i in range(1, min(3, len(parts)) + 1):\n                    all_ns.add(\".\".join(parts[:i]))\n    # variant/instance/project counts from namespaces_summary (all variants)\n    summary = {r[\"ns_path\"]: dict(r) for r in con.execute(\"SELECT * FROM namespaces_summary\")}\n    for ns in sorted(all_ns):\n        s = summary.get(ns, {})\n        mods_primary = sum(1 for m in modules if primary.get(m) == ns)\n        ns_rows.append({\n            \"ns_path\": ns,\n            \"depth\": ns.count(\".\") + 1,\n            \"root\": root_of(ns),\n            \"canonical_decls\": sum(ns_decl_kinds[ns].values()),\n            \"kinds\": dict(sorted(ns_decl_kinds[ns].items())),\n            \"variants\": s.get(\"variant_count\", 0),\n            \"instances\": s.get(\"instance_count\", 0),\n            \"projects\": bin(s.get(\"project_mask\", 0)).count(\"1\"),\n            \"modules_primary\": mods_primary,\n            \"example_relpath\": s.get(\"example_relpath\", \"\"),\n        })\n\n    # ---- cluster edges (depth<=3), touching core ----\n    cedge = Counter()\n    for s, d in edges:\n        sc, dc = primary.get(s, \"(none)\"), primary.get(d, \"(none)\")\n        if root_of(sc) in CORE_ROOTS or root_of(dc) in CORE_ROOTS:\n            cedge[(sc, dc)] += 1\n\n    # ---- hubs (top 100 defining per root) ----\n    hub_rows = []\n    hubs_by_root = {}\n    for root in CORE_ROOTS:\n        ranked = sorted(defining[root], key=lambda m: (-indeg[m], -indeg_variant[m], m))[:100]\n        hubs_by_root[root] = ranked\n        for i, m in enumerate(ranked, 1):\n            mm = modules[m]\n            kinds = Counter(d[\"kind\"] for d in can_decls.get(m, []))\n            hub_rows.append({\n                \"root\": root, \"rank\": i, \"module\": m, \"relpath\": mm[\"relpath\"],\n                \"rep_project\": rep_project.get((mm[\"relpath\"], mm[\"canonical_sha\"]), \"\"),\n                \"indegree\": indeg[m], \"indegree_variant_rows\": indeg_variant[m],\n                \"topo_layer\": mm[\"topo_layer\"], \"variants\": mm[\"n_variants\"],\n                \"projects\": bin(mm[\"project_mask\"]).count(\"1\"),\n                \"primary_cluster\": primary.get(m, \"(none)\"),\n                \"canonical_decls\": sum(kinds.values()), \"kinds\": dict(sorted(kinds.items())),\n            })\n\n    # ---- boundary (primary-cluster consumers) ----\n    boundary_rows = []\n    boundary_by_pair = {}\n    for consumer in CONSUMER_ROOTS:\n        for root in CORE_ROOTS:\n            cnt = Counter()\n            for s, d in edges:\n                if root_of(primary.get(s, \"\")) == consumer and d in defining[root]:\n                    cnt[d] += 1\n            ranked = [m for m, _ in sorted(cnt.items(), key=lambda kv: (-kv[1], -indeg[kv[0]], kv[0]))]\n            boundary_by_pair[(consumer, root)] = ranked\n            for i, m in enumerate(ranked[:100], 1):\n                mm = modules[m]\n                kinds = Counter(d[\"kind\"] for d in can_decls.get(m, []))\n                boundary_rows.append({\n                    \"consumer_root\": consumer, \"core_root\": root, \"rank\": i, \"module\": m,\n                    \"relpath\": mm[\"relpath\"],\n                    \"rep_project\": rep_project.get((mm[\"relpath\"], mm[\"canonical_sha\"]), \"\"),\n                    \"consumer_importers\": cnt[m], \"indegree\": indeg[m],\n                    \"topo_layer\": mm[\"topo_layer\"], \"projects\": bin(mm[\"project_mask\"]).count(\"1\"),\n                    \"primary_cluster\": primary.get(m, \"(none)\"),\n                    \"canonical_decls\": sum(kinds.values()), \"kinds\": dict(sorted(kinds.items())),\n                })\n\n    # ---- declarations extract: class/inductive/structure/abbrev, canonical, distinct ----\n    decl_rows = []\n    seen = set()\n    for root in CORE_ROOTS:\n        for m in sorted(defining[root]):\n            for d in can_decls.get(m, []):\n                if d[\"kind\"] not in (\"class\", \"inductive\", \"structure\", \"abbrev\"):\n                    continue\n                key = (d[\"full_name\"], d[\"defined_in_relpath\"])\n                if key in seen:\n                    continue\n                seen.add(key)\n                if root_of(d[\"enclosing_namespace\"]) != root and not (\n                    d[\"enclosing_namespace\"] == root or d[\"enclosing_namespace\"].startswith(root + \".\")\n                ):\n                    continue\n                mm = modules[m]\n                decl_rows.append({\n                    \"root\": root, \"kind\": d[\"kind\"], \"full_name\": d[\"full_name\"],\n                    \"decl_name\": d[\"decl_name\"], \"base_name\": d[\"base_name\"],\n                    \"enclosing_namespace\": d[\"enclosing_namespace\"], \"module\": m,\n                    \"relpath\": d[\"defined_in_relpath\"],\n                    \"rep_project\": rep_project.get((d[\"defined_in_relpath\"], mm[\"canonical_sha\"]), \"\"),\n                    \"line_no\": d[\"line_no\"], \"signature\": d[\"signature\"],\n                })\n    decl_rows.sort(key=lambda r: (r[\"root\"], r[\"kind\"], r[\"full_name\"], r[\"relpath\"]))\n\n    # ---- exported signatures: all decls in hubs + top-50 boundary per pair ----\n    sig_modules = set()\n    for v in hubs_by_root.values():\n        sig_modules.update(v)\n    for v in boundary_by_pair.values():\n        sig_modules.update(v[:50])\n    sig_rows = []\n    for m in sorted(sig_modules):\n        mm = modules[m]\n        for d in can_decls.get(m, []):\n            sig_rows.append({\n                \"module\": m, \"relpath\": d[\"defined_in_relpath\"],\n                \"rep_project\": rep_project.get((d[\"defined_in_relpath\"], mm[\"canonical_sha\"]), \"\"),\n                \"primary_cluster\": primary.get(m, \"(none)\"),\n                \"kind\": d[\"kind\"], \"full_name\": d[\"full_name\"], \"base_name\": d[\"base_name\"],\n                \"enclosing_namespace\": d[\"enclosing_namespace\"], \"line_no\": d[\"line_no\"],\n                \"signature\": d[\"signature\"],\n            })\n    sig_rows.sort(key=lambda r: (r[\"module\"], r[\"line_no\"], r[\"full_name\"]))\n\n    # ---- Q usage ----\n    q_modules = {m for m in modules if modules[m][\"layer\"] == \"Q\"}\n    symbols = json.loads((MAPS / \"symbols.json\").read_text()) if (MAPS / \"symbols.json\").exists() else {}\n    q_leaf_name = {}\n    for leaf, e in symbols.items():\n        nss = e.get(\"namespaces\") or [e.get(\"namespace\", \"\")]\n        if any(ns and (ns == p or ns.startswith(p + \".\")) for ns in nss for p in Q_NS_PREFIXES):\n            q_leaf_name[leaf] = e.get(\"name\")\n    # also direct Q decl leaves from Q canonical decls named in q map via namespaces filter above is enough\n\n    def transitive(start):\n        seen_m = set()\n        dq = deque(graph.get(start, ()))\n        while dq:\n            n = dq.popleft()\n            if n in seen_m:\n                continue\n            seen_m.add(n)\n            dq.extend(graph.get(n, ()))\n        return seen_m\n\n    q_rows = []\n    for m in sorted(sig_modules):\n        direct_q = sorted(d for d in graph.get(m, ()) if d in q_modules)\n        reach = transitive(m)\n        tq = sorted(x for x in reach if x in q_modules)\n        toks = Counter()\n        for d in can_decls.get(m, []):\n            for t in OBF_RE.findall(d[\"signature\"] or \"\"):\n                if t in q_leaf_name:\n                    toks[t] += 1\n        q_rows.append({\n            \"module\": m, \"relpath\": modules[m][\"relpath\"],\n            \"primary_cluster\": primary.get(m, \"(none)\"),\n            \"direct_Q_imports\": \";\".join(direct_q),\n            \"transitive_Q_modules\": len(tq),\n            \"transitive_Q_list\": \";\".join(tq),\n            \"Q_leaves_in_signatures\": \";\".join(f\"{t}={q_leaf_name[t]}:{c}\" for t, c in sorted(toks.items()) if isinstance(q_leaf_name[t], str)),\n        })\n\n    con.close()\n\n    # ---- write TSVs ----\n    def write_tsv(path, rows, fields):\n        lines = [\"\\t\".join(fields)]\n        for r in rows:\n            vals = []\n            for f in fields:\n                v = r.get(f, \"\")\n                if isinstance(v, dict):\n                    v = \",\".join(f\"{k}={v[k]}\" for k in sorted(v))\n                vals.append(str(v).replace(\"\\t\", \" \").replace(\"\\n\", \" \"))\n            lines.append(\"\\t\".join(vals))\n        path.write_text(\"\\n\".join(lines) + \"\\n\")\n\n    write_tsv(INDEX / \"core_subnamespaces.tsv\",\n              sorted(ns_rows, key=lambda r: (r[\"root\"], -r[\"variants\"], r[\"ns_path\"])),\n              [\"ns_path\", \"depth\", \"root\", \"canonical_decls\", \"kinds\", \"variants\", \"instances\", \"projects\", \"modules_primary\", \"example_relpath\"])\n    write_tsv(INDEX / \"core_edges.tsv\",\n              [{\"src_cluster\": s, \"dst_cluster\": d, \"distinct_src_modules\": c} for (s, d), c in sorted(cedge.items(), key=lambda kv: (-kv[1], kv[0]))],\n              [\"src_cluster\", \"dst_cluster\", \"distinct_src_modules\"])\n    write_tsv(INDEX / \"core_hubs.tsv\", hub_rows,\n              [\"root\", \"rank\", \"module\", \"relpath\", \"rep_project\", \"indegree\", \"indegree_variant_rows\", \"topo_layer\", \"variants\", \"projects\", \"primary_cluster\", \"canonical_decls\", \"kinds\"])\n    write_tsv(INDEX / \"core_boundary.tsv\", boundary_rows,\n              [\"consumer_root\", \"core_root\", \"rank\", \"module\", \"relpath\", \"rep_project\", \"consumer_importers\", \"indegree\", \"topo_layer\", \"projects\", \"primary_cluster\", \"canonical_decls\", \"kinds\"])\n    write_tsv(INDEX / \"core_declarations.tsv\", decl_rows,\n              [\"root\", \"kind\", \"full_name\", \"decl_name\", \"base_name\", \"enclosing_namespace\", \"module\", \"relpath\", \"rep_project\", \"line_no\", \"signature\"])\n    write_tsv(INDEX / \"core_exported_signatures.tsv\", sig_rows,\n              [\"module\", \"relpath\", \"rep_project\", \"primary_cluster\", \"kind\", \"full_name\", \"base_name\", \"enclosing_namespace\", \"line_no\", \"signature\"])\n    write_tsv(INDEX / \"core_q_usage.tsv\", q_rows,\n              [\"module\", \"relpath\", \"primary_cluster\", \"direct_Q_imports\", \"transitive_Q_modules\", \"transitive_Q_list\", \"Q_leaves_in_signatures\"])\n\n    # ---- markdown summary ----\n    def tbl(headers, rows):\n        out = [\"| \" + \" | \".join(headers) + \" |\", \"|\" + \"|\".join(\"---\" for _ in headers) + \"|\"]\n        out += [\"| \" + \" | \".join(str(x) for x in r) + \" |\" for r in rows]\n        return \"\\n\".join(out)\n\n    lines = [\n        \"# Core dump — w357961 / w387988 (Phase 3)\",\n        \"\",\n        \"Generated by `tools/dump_core.py` from `index/repo.sqlite` (canonical-variant declarations;\",\n        \"union module graph; primary depth<=3 clusters — see the tool docstring for definitions).\",\n        \"Signatures are the index's regex extracts (truncated at first `:=`); read source files for exact\",\n        \"statements. Representative project = first project (sorted) containing the canonical variant.\",\n        \"\",\n    ]\n    for root in CORE_ROOTS:\n        proj_union = 0\n        for m in defining[root]:\n            proj_union |= modules[m][\"project_mask\"]\n        lines.append(f\"## {root}\")\n        lines.append(\"\")\n        lines.append(f\"- Modules defining declarations under root: {len(defining[root])}; projects (union mask): {bin(proj_union).count('1')}\")\n        lines.append(f\"- Canonical distinct class/inductive/structure/abbrev declarations: \"\n                     f\"{sum(1 for r in decl_rows if r['root']==root)} \"\n                     f\"({Counter(r['kind'] for r in decl_rows if r['root']==root)})\")\n        lines.append(\"\")\n        lines.append(\"Depth-2 sub-namespaces (by variants):\")\n        lines.append(\"\")\n        d2 = [r for r in ns_rows if r[\"root\"] == root and r[\"depth\"] == 2]\n        lines.append(tbl([\"ns\", \"variants\", \"instances\", \"projects\", \"canonical_decls\", \"modules_primary\", \"kinds\"],\n                         [(r[\"ns_path\"], r[\"variants\"], r[\"instances\"], r[\"projects\"], r[\"canonical_decls\"], r[\"modules_primary\"], r[\"kinds\"]) for r in sorted(d2, key=lambda x: (-x[\"variants\"], x[\"ns_path\"]))]))\n        lines.append(\"\")\n        lines.append(f\"Top 20 hubs defining `{root}`:\")\n        lines.append(\"\")\n        lines.append(tbl([\"rank\", \"module\", \"indeg\", \"topo\", \"projects\", \"primary_cluster\", \"decls\", \"rep\"],\n                         [(r[\"rank\"], r[\"module\"], r[\"indegree\"], r[\"topo_layer\"], r[\"projects\"], r[\"primary_cluster\"], r[\"canonical_decls\"], f\"{r['rep_project']}:{r['relpath']}\") for r in hub_rows if r[\"root\"] == root and r[\"rank\"] <= 20]))\n        lines.append(\"\")\n    lines += [\"## Sub-namespace dependency edges (depth<=3, top 80)\", \"\"]\n    lines.append(tbl([\"src_cluster\", \"dst_cluster\", \"distinct_src_modules\"],\n                     [(s, d, c) for (s, d), c in sorted(cedge.items(), key=lambda kv: (-kv[1], kv[0]))[:80]]))\n    lines += [\"\", \"Full edge list: `index/core_edges.tsv`.\", \"\", \"## Export boundary (top 20 per consumer x core root)\", \"\"]\n    for consumer in CONSUMER_ROOTS:\n        for root in CORE_ROOTS:\n            lines.append(f\"### primary `{consumer}` -> defining `{root}`\")\n            lines.append(\"\")\n            rows = [r for r in boundary_rows if r[\"consumer_root\"] == consumer and r[\"core_root\"] == root][:20]\n            if rows:\n                lines.append(tbl([\"rank\", \"module\", \"importers\", \"indeg\", \"topo\", \"primary_cluster\", \"rep\"],\n                                 [(r[\"rank\"], r[\"module\"], r[\"consumer_importers\"], r[\"indegree\"], r[\"topo_layer\"], r[\"primary_cluster\"], f\"{r['rep_project']}:{r['relpath']}\") for r in rows]))\n            else:\n                lines.append(\"- none\")\n            lines.append(\"\")\n    lines += [\"## Classes and inductives (canonical, distinct)\", \"\"]\n    for root in CORE_ROOTS:\n        lines.append(f\"### {root}\")\n        lines.append(\"\")\n        for r in decl_rows:\n            if r[\"root\"] == root and r[\"kind\"] in (\"class\", \"inductive\"):\n                lines.append(f\"- `{r['kind']}` `{r['full_name']}` @ {r['rep_project']}:{r['relpath']}:{r['line_no']} :: {r['signature'][:240]}\")\n        lines.append(\"\")\n    lines.append(\"All structure/abbrev declarations (and the above) with full signatures: `index/core_declarations.tsv`.\")\n    lines.append(\"All declarations in hub/boundary modules: `index/core_exported_signatures.tsv`.\")\n    lines.append(\"Q imports/leaves per selected module: `index/core_q_usage.tsv`.\")\n    lines.append(\"\")\n    (INDEX / \"core_dump.md\").write_text(\"\\n\".join(lines) + \"\\n\")\n\n    print(f\"wrote index/core_dump.md + 6 TSVs; hubs={len(hubs_by_root['w357961'])}+{len(hubs_by_root['w387988'])} \"\n          f\"boundary_rows={len(boundary_rows)} decl_rows={len(decl_rows)} sig_rows={len(sig_rows)} sig_modules={len(sig_modules)}\")\n    return 0\n\n\nif __name__ == \"__main__\":\n    sys.exit(main())\n"
}
```

Created file successfully: tools/dump_core.py

---

## Assistant

_Thinking:_



**Tool: edit**

**Input:**
```json
{
  "path": "tools/dump_core.py",
  "oldString": "    # canonical declarations per module\n    can_decls = defaultdict(list)  # module -> list of dicts\n    for r in con.execute(\n        \"SELECT full_name, decl_name, base_name, kind, enclosing_namespace, defined_in_relpath, \"\n        \"defined_in_module, line_no, signature FROM declarations\"\n    ):\n        mm = modules.get(r[\"defined_in_module\"])\n        if mm and mm[\"canonical_sha\"] == con.execute(\n            \"SELECT 1 FROM modules WHERE module=? AND canonical_sha=?\", (r[\"defined_in_module\"], r[\"defined_in_sha256\"])\n        ).fetchone():\n            can_decls[r[\"defined_in_module\"]].append(dict(r))\n    # The subquery above is O(n^2) risk-free only because the PK index on\n    # modules(module) keeps it cheap; simpler: rebuild by sha map.\n    sha_of = {m: mm[\"canonical_sha\"] for m, mm in modules.items()}",
  "newString": "    # canonical declarations per module (sha == modules.canonical_sha)\n    sha_of = {m: mm[\"canonical_sha\"] for m, mm in modules.items()}"
}
```

Edited tools/dump_core.py (1 replacement)

---

## Assistant

**Tool: shell**

**Input:**
```json
{
  "command": "time python3 tools/dump_core.py; ls -lh index/core_*"
}
```

wrote index/core_dump.md + 6 TSVs; hubs=100+100 boundary_rows=300 decl_rows=1300 sig_rows=6089 sig_modules=264
python3 tools/dump_core.py  3.96s user 0.67s system 90% cpu 5.092 total
-rw-r--r--@ 1 ggjon  staff    30K 16 Dec 12:12 index/core_boundary.tsv
-rw-r--r--@ 1 ggjon  staff   421K 16 Dec 12:12 index/core_declarations.tsv
-rw-r--r--@ 1 ggjon  staff    39K 16 Dec 12:12 index/core_dump.md
-rw-r--r--@ 1 ggjon  staff   246K 16 Dec 12:12 index/core_edges.tsv
-rw-r--r--@ 1 ggjon  staff   1.2M 16 Dec 12:12 index/core_exported_signatures.tsv
-rw-r--r--@ 1 ggjon  staff    18K 16 Dec 12:12 index/core_hubs.tsv
-rw-r--r--@ 1 ggjon  staff    22K 16 Dec 12:12 index/core_q_usage.tsv
-rw-r--r--@ 1 ggjon  staff    75K 16 Dec 12:12 index/core_subnamespaces.tsv


---

## Assistant

_Thinking:_



**Tool: read**

**Input:**
```json
{
  "path": "index/core_dump.md"
}
```

Read file index/core_dump.md, lines 1-529
1: # Core dump — w357961 / w387988 (Phase 3)
2: 
3: Generated by `tools/dump_core.py` from `index/repo.sqlite` (canonical-variant declarations;
4: union module graph; primary depth<=3 clusters — see the tool docstring for definitions).
5: Signatures are the index's regex extracts (truncated at first `:=`); read source files for exact
6: statements. Representative project = first project (sorted) containing the canonical variant.
7: 
8: ## w357961
9: 
10: - Modules defining declarations under root: 2268; projects (union mask): 15
11: - Canonical distinct class/inductive/structure/abbrev declarations: 1146 (Counter({'structure': 556, 'abbrev': 553, 'inductive': 28, 'class': 9}))
12: 
13: Depth-2 sub-namespaces (by variants):
14: 
15: | ns | variants | instances | projects | canonical_decls | modules_primary | kinds |
16: |---|---|---|---|---|---|---|
17: | w357961.w534253 | 1368 | 1368 | 1 | 2504 | 0 | {'abbrev': 46, 'def': 263, 'inductive': 4, 'instance': 2, 'lemma': 6, 'structure': 42, 'theorem': 2141} |
18: | w357961.w080701 | 1034 | 7690 | 15 | 7826 | 152 | {'abbrev': 98, 'def': 819, 'inductive': 5, 'instance': 4, 'structure': 143, 'theorem': 6757} |
19: | w357961.v174784 | 545 | 4170 | 15 | 3783 | 60 | {'abbrev': 65, 'def': 637, 'inductive': 5, 'instance': 2, 'structure': 64, 'theorem': 3010} |
20: | w357961.w560388 | 440 | 3080 | 15 | 3783 | 46 | {'abbrev': 66, 'def': 523, 'inductive': 5, 'instance': 1, 'structure': 59, 'theorem': 3129} |
21: | w357961.v810778 | 427 | 3315 | 15 | 3065 | 60 | {'abbrev': 137, 'class': 1, 'def': 705, 'lemma': 1826, 'structure': 54, 'theorem': 342} |
22: | w357961.w075803 | 273 | 1924 | 15 | 1785 | 14 | {'abbrev': 47, 'class': 1, 'def': 231, 'inductive': 1, 'structure': 27, 'theorem': 1478} |
23: | w357961.w904492 | 206 | 1560 | 15 | 1692 | 18 | {'abbrev': 8, 'def': 184, 'inductive': 1, 'structure': 16, 'theorem': 1483} |
24: | w357961.w560912 | 114 | 854 | 15 | 789 | 32 | {'abbrev': 1, 'def': 48, 'structure': 8, 'theorem': 732} |
25: | w357961.w322504 | 63 | 467 | 15 | 476 | 16 | {'abbrev': 6, 'def': 59, 'structure': 7, 'theorem': 404} |
26: | w357961.v747052 | 50 | 375 | 15 | 345 | 6 | {'def': 45, 'inductive': 1, 'structure': 3, 'theorem': 296} |
27: | w357961.v746865 | 44 | 345 | 15 | 371 | 12 | {'abbrev': 10, 'def': 35, 'inductive': 1, 'structure': 5, 'theorem': 320} |
28: | w357961.v622112 | 37 | 277 | 15 | 155 | 14 | {'def': 26, 'structure': 2, 'theorem': 127} |
29: | w357961.v767560 | 37 | 283 | 15 | 195 | 10 | {'def': 17, 'structure': 2, 'theorem': 176} |
30: | w357961.w080086 | 35 | 270 | 15 | 206 | 10 | {'abbrev': 8, 'def': 50, 'structure': 1, 'theorem': 147} |
31: | w357961.v816579 | 32 | 240 | 15 | 109 | 4 | {'abbrev': 3, 'def': 15, 'theorem': 91} |
32: | w357961.v556251 | 29 | 225 | 15 | 263 | 8 | {'abbrev': 2, 'def': 23, 'structure': 5, 'theorem': 233} |
33: | w357961.w903466 | 25 | 195 | 15 | 160 | 8 | {'def': 7, 'structure': 2, 'theorem': 151} |
34: | w357961.v887503 | 18 | 135 | 15 | 104 | 8 | {'def': 14, 'structure': 1, 'theorem': 89} |
35: | w357961.w243668 | 18 | 135 | 15 | 173 | 8 | {'abbrev': 2, 'def': 23, 'structure': 2, 'theorem': 146} |
36: | w357961.v412880 | 16 | 120 | 15 | 112 | 5 | {'abbrev': 1, 'def': 15, 'inductive': 1, 'theorem': 95} |
37: | w357961.w339620 | 16 | 120 | 15 | 94 | 6 | {'def': 11, 'structure': 1, 'theorem': 82} |
38: | w357961.w371586 | 12 | 90 | 15 | 79 | 6 | {'def': 4, 'theorem': 75} |
39: | w357961.w372599 | 12 | 90 | 15 | 61 | 6 | {'abbrev': 1, 'def': 14, 'theorem': 46} |
40: | w357961.w417094 | 12 | 90 | 15 | 73 | 3 | {'abbrev': 2, 'def': 11, 'structure': 1, 'theorem': 59} |
41: | w357961.w694147 | 12 | 90 | 15 | 62 | 0 | {'def': 3, 'instance': 1, 'theorem': 58} |
42: | w357961.w733841 | 12 | 90 | 15 | 54 | 5 | {'def': 3, 'theorem': 51} |
43: | w357961.w877358 | 12 | 87 | 15 | 53 | 2 | {'def': 5, 'theorem': 48} |
44: | w357961.w924590 | 12 | 90 | 15 | 54 | 4 | {'def': 2, 'theorem': 52} |
45: | w357961.w791443 | 11 | 90 | 15 | 39 | 3 | {'def': 4, 'structure': 3, 'theorem': 32} |
46: | w357961.w919496 | 11 | 90 | 15 | 70 | 4 | {'def': 5, 'theorem': 65} |
47: | w357961.v359527 | 10 | 75 | 15 | 20 | 3 | {'def': 1, 'structure': 1, 'theorem': 18} |
48: | w357961.w010284 | 10 | 73 | 15 | 64 | 5 | {'def': 7, 'structure': 2, 'theorem': 55} |
49: | w357961.w145762 | 10 | 75 | 15 | 138 | 4 | {'abbrev': 2, 'def': 28, 'structure': 3, 'theorem': 105} |
50: | w357961.w226869 | 10 | 75 | 15 | 88 | 5 | {'def': 8, 'theorem': 80} |
51: | w357961.w289466 | 10 | 75 | 15 | 100 | 5 | {'abbrev': 1, 'def': 12, 'theorem': 87} |
52: | w357961.w305454 | 10 | 75 | 15 | 62 | 5 | {'def': 9, 'structure': 1, 'theorem': 52} |
53: | w357961.w573529 | 10 | 75 | 15 | 50 | 3 | {'abbrev': 1, 'def': 9, 'structure': 4, 'theorem': 36} |
54: | w357961.w668174 | 10 | 75 | 15 | 49 | 5 | {'def': 1, 'theorem': 48} |
55: | w357961.w773256 | 10 | 75 | 15 | 123 | 5 | {'abbrev': 4, 'def': 15, 'inductive': 1, 'structure': 2, 'theorem': 101} |
56: | w357961.w898840 | 10 | 75 | 15 | 86 | 4 | {'def': 13, 'structure': 1, 'theorem': 72} |
57: | w357961.v982146 | 8 | 60 | 15 | 107 | 3 | {'abbrev': 1, 'def': 23, 'inductive': 1, 'structure': 2, 'theorem': 80} |
58: | w357961.w083745 | 8 | 60 | 15 | 67 | 4 | {'def': 6, 'theorem': 61} |
59: | w357961.w113337 | 8 | 60 | 15 | 111 | 4 | {'abbrev': 2, 'def': 15, 'structure': 1, 'theorem': 93} |
60: | w357961.w219305 | 8 | 60 | 15 | 77 | 4 | {'abbrev': 1, 'def': 8, 'theorem': 68} |
61: | w357961.w266676 | 8 | 60 | 15 | 32 | 4 | {'def': 8, 'theorem': 24} |
62: | w357961.w272062 | 8 | 60 | 15 | 38 | 3 | {'abbrev': 1, 'def': 5, 'structure': 1, 'theorem': 31} |
63: | w357961.w529903 | 8 | 60 | 15 | 58 | 4 | {'abbrev': 4, 'def': 2, 'theorem': 52} |
64: | w357961.w606336 | 8 | 60 | 15 | 14 | 4 | {'theorem': 14} |
65: | w357961.w645948 | 8 | 60 | 15 | 49 | 4 | {'abbrev': 3, 'def': 1, 'theorem': 45} |
66: | w357961.w668215 | 8 | 60 | 15 | 59 | 4 | {'abbrev': 1, 'def': 7, 'theorem': 51} |
67: | w357961.w803861 | 8 | 60 | 15 | 41 | 4 | {'def': 5, 'theorem': 36} |
68: | w357961.w859841 | 8 | 60 | 15 | 62 | 2 | {'def': 3, 'structure': 1, 'theorem': 58} |
69: | w357961.w915910 | 8 | 60 | 15 | 35 | 4 | {'abbrev': 2, 'def': 3, 'theorem': 30} |
70: | w357961.w925553 | 8 | 60 | 15 | 49 | 2 | {'def': 3, 'structure': 2, 'theorem': 44} |
71: | w357961.w982506 | 8 | 60 | 15 | 54 | 4 | {'abbrev': 4, 'def': 6, 'theorem': 44} |
72: | w357961.Flat | 7 | 60 | 15 | 33 | 2 | {'def': 4, 'theorem': 29} |
73: | w357961.w142571 | 7 | 60 | 15 | 93 | 3 | {'def': 17, 'structure': 1, 'theorem': 75} |
74: | w357961.w722610 | 7 | 60 | 15 | 22 | 2 | {'def': 1, 'theorem': 21} |
75: | w357961.Liouville | 6 | 45 | 15 | 24 | 3 | {'abbrev': 1, 'def': 3, 'theorem': 20} |
76: | w357961.OrderDual | 6 | 45 | 15 | 38 | 3 | {'def': 6, 'theorem': 32} |
77: | w357961.v100803 | 6 | 45 | 15 | 27 | 2 | {'def': 3, 'theorem': 24} |
78: | w357961.v517067 | 6 | 45 | 15 | 50 | 3 | {'def': 3, 'theorem': 47} |
79: | w357961.v651840 | 6 | 45 | 15 | 45 | 3 | {'def': 4, 'structure': 2, 'theorem': 39} |
80: | w357961.w023195 | 6 | 45 | 15 | 38 | 3 | {'def': 3, 'structure': 2, 'theorem': 33} |
81: | w357961.w167928 | 6 | 45 | 15 | 68 | 3 | {'def': 7, 'structure': 2, 'theorem': 59} |
82: | w357961.w179441 | 6 | 45 | 15 | 70 | 3 | {'abbrev': 1, 'def': 6, 'theorem': 63} |
83: | w357961.w209440 | 6 | 45 | 15 | 23 | 3 | {'def': 1, 'theorem': 22} |
84: | w357961.w253223 | 6 | 45 | 15 | 64 | 3 | {'def': 3, 'structure': 2, 'theorem': 59} |
85: | w357961.w530795 | 6 | 45 | 15 | 30 | 3 | {'def': 2, 'theorem': 28} |
86: | w357961.w561779 | 6 | 45 | 15 | 67 | 3 | {'def': 10, 'structure': 3, 'theorem': 54} |
87: | w357961.w596697 | 6 | 45 | 15 | 44 | 1 | {'def': 4, 'structure': 2, 'theorem': 38} |
88: | w357961.w658596 | 6 | 45 | 15 | 38 | 3 | {'def': 2, 'structure': 1, 'theorem': 35} |
89: | w357961.w708050 | 6 | 45 | 15 | 17 | 3 | {'abbrev': 1, 'def': 2, 'theorem': 14} |
90: | w357961.w737548 | 6 | 45 | 15 | 24 | 3 | {'def': 4, 'theorem': 20} |
91: | w357961.w738040 | 6 | 45 | 15 | 50 | 1 | {'abbrev': 1, 'def': 4, 'theorem': 45} |
92: | w357961.w748590 | 6 | 45 | 15 | 47 | 2 | {'def': 3, 'structure': 1, 'theorem': 43} |
93: | w357961.w748890 | 6 | 45 | 15 | 75 | 3 | {'def': 1, 'theorem': 74} |
94: | w357961.w758492 | 6 | 45 | 15 | 26 | 2 | {'abbrev': 1, 'def': 3, 'theorem': 22} |
95: | w357961.w790957 | 6 | 45 | 15 | 54 | 3 | {'def': 8, 'structure': 1, 'theorem': 45} |
96: | w357961.w792033 | 6 | 45 | 15 | 20 | 3 | {'def': 1, 'theorem': 19} |
97: | w357961.w801853 | 6 | 45 | 15 | 35 | 2 | {'def': 4, 'theorem': 31} |
98: | w357961.w883257 | 6 | 45 | 15 | 55 | 3 | {'def': 12, 'theorem': 43} |
99: | w357961.w889567 | 6 | 45 | 15 | 59 | 2 | {'def': 4, 'structure': 1, 'theorem': 54} |
100: | w357961.w904066 | 6 | 45 | 15 | 39 | 3 | {'theorem': 39} |
101: | w357961.w959719 | 6 | 45 | 15 | 59 | 3 | {'def': 5, 'theorem': 54} |
102: | w357961.w960171 | 6 | 45 | 15 | 25 | 3 | {'def': 2, 'theorem': 23} |
103: | w357961.w961244 | 6 | 45 | 15 | 20 | 0 | {'def': 3, 'theorem': 17} |
104: | w357961.v294081 | 4 | 30 | 15 | 22 | 2 | {'def': 3, 'theorem': 19} |
105: | w357961.v407128 | 4 | 30 | 15 | 7 | 1 | {'theorem': 7} |
106: | w357961.w043413 | 4 | 30 | 15 | 16 | 1 | {'def': 2, 'theorem': 14} |
107: | w357961.w058570 | 4 | 30 | 15 | 37 | 1 | {'def': 5, 'structure': 1, 'theorem': 31} |
108: | w357961.w081155 | 4 | 30 | 15 | 31 | 2 | {'def': 1, 'theorem': 30} |
109: | w357961.w225091 | 4 | 30 | 15 | 41 | 2 | {'abbrev': 1, 'def': 7, 'theorem': 33} |
110: | w357961.w257410 | 4 | 30 | 15 | 37 | 2 | {'abbrev': 1, 'theorem': 36} |
111: | w357961.w258630 | 4 | 30 | 15 | 26 | 2 | {'def': 4, 'theorem': 22} |
112: | w357961.w331419 | 4 | 30 | 15 | 17 | 2 | {'def': 1, 'theorem': 16} |
113: | w357961.w421636 | 4 | 30 | 15 | 44 | 2 | {'def': 3, 'theorem': 41} |
114: | w357961.w433123 | 4 | 30 | 15 | 42 | 2 | {'def': 11, 'theorem': 31} |
115: | w357961.w481926 | 4 | 29 | 15 | 9 | 2 | {'def': 1, 'theorem': 8} |
116: | w357961.w496227 | 4 | 30 | 15 | 11 | 2 | {'theorem': 11} |
117: | w357961.w510657 | 4 | 30 | 15 | 12 | 2 | {'theorem': 12} |
118: | w357961.w521115 | 4 | 30 | 15 | 20 | 2 | {'def': 1, 'theorem': 19} |
119: | w357961.w547288 | 4 | 30 | 15 | 11 | 2 | {'theorem': 11} |
120: | w357961.w694434 | 4 | 30 | 15 | 36 | 2 | {'def': 10, 'theorem': 26} |
121: | w357961.w766543 | 4 | 30 | 15 | 37 | 2 | {'theorem': 37} |
122: | w357961.w816265 | 4 | 30 | 15 | 16 | 1 | {'def': 2, 'theorem': 14} |
123: | w357961.w927660 | 4 | 28 | 14 | 21 | 2 | {'abbrev': 1, 'theorem': 20} |
124: | w357961.w932335 | 4 | 30 | 15 | 46 | 2 | {'def': 3, 'theorem': 43} |
125: | w357961.w993984 | 4 | 30 | 15 | 32 | 2 | {'abbrev': 1, 'def': 1, 'structure': 2, 'theorem': 28} |
126: | w357961.w911996 | 3 | 30 | 15 | 17 | 0 | {'def': 12, 'theorem': 5} |
127: | w357961.v000409 | 2 | 15 | 15 | 16 | 1 | {'def': 4, 'theorem': 12} |
128: | w357961.v208099 | 2 | 15 | 15 | 18 | 1 | {'theorem': 18} |
129: | w357961.v354363 | 2 | 15 | 15 | 8 | 1 | {'def': 2, 'theorem': 6} |
130: | w357961.v602443 | 2 | 15 | 15 | 8 | 1 | {'theorem': 8} |
131: | w357961.v631890 | 2 | 15 | 15 | 27 | 1 | {'def': 4, 'structure': 1, 'theorem': 22} |
132: | w357961.w003241 | 2 | 15 | 15 | 3 | 1 | {'theorem': 3} |
133: | w357961.w046433 | 2 | 15 | 15 | 12 | 1 | {'def': 2, 'theorem': 10} |
134: | w357961.w286801 | 2 | 15 | 15 | 27 | 1 | {'def': 1, 'theorem': 26} |
135: | w357961.w304782 | 2 | 15 | 15 | 8 | 1 | {'theorem': 8} |
136: | w357961.w359708 | 2 | 15 | 15 | 20 | 1 | {'def': 1, 'theorem': 19} |
137: | w357961.w420018 | 2 | 15 | 15 | 42 | 1 | {'def': 4, 'theorem': 38} |
138: | w357961.w431610 | 2 | 15 | 15 | 44 | 1 | {'abbrev': 2, 'def': 2, 'structure': 1, 'theorem': 39} |
139: | w357961.w529494 | 2 | 15 | 15 | 5 | 0 | {'theorem': 5} |
140: | w357961.w545443 | 2 | 15 | 15 | 26 | 0 | {'def': 9, 'structure': 1, 'theorem': 16} |
141: | w357961.w584766 | 2 | 15 | 15 | 8 | 1 | {'def': 1, 'theorem': 7} |
142: | w357961.w615083 | 2 | 15 | 15 | 5 | 1 | {'theorem': 5} |
143: | w357961.w716417 | 2 | 15 | 15 | 12 | 1 | {'theorem': 12} |
144: | w357961.w724855 | 2 | 15 | 15 | 6 | 1 | {'def': 1, 'theorem': 5} |
145: | w357961.w756613 | 2 | 15 | 15 | 3 | 1 | {'theorem': 3} |
146: | w357961.w757818 | 2 | 15 | 15 | 15 | 1 | {'def': 3, 'theorem': 12} |
147: | w357961.w766327 | 2 | 15 | 15 | 6 | 0 | {'theorem': 6} |
148: | w357961.w774696 | 2 | 15 | 15 | 33 | 0 | {'def': 1, 'structure': 2, 'theorem': 30} |
149: | w357961.w778370 | 2 | 15 | 15 | 14 | 1 | {'def': 2, 'theorem': 12} |
150: | w357961.w820203 | 2 | 15 | 15 | 12 | 1 | {'def': 1, 'theorem': 11} |
151: | w357961.w843695 | 2 | 15 | 15 | 6 | 0 | {'theorem': 6} |
152: | w357961.w857404 | 2 | 15 | 15 | 5 | 1 | {'def': 1, 'theorem': 4} |
153: | w357961.w860702 | 2 | 15 | 15 | 7 | 1 | {'theorem': 7} |
154: | w357961.w895936 | 2 | 15 | 15 | 4 | 0 | {'theorem': 4} |
155: | w357961.w946979 | 2 | 15 | 15 | 5 | 1 | {'theorem': 5} |
156: | w357961.w972188 | 2 | 15 | 15 | 7 | 0 | {'theorem': 7} |
157: 
158: Top 20 hubs defining `w357961`:
159: 
160: | rank | module | indeg | topo | projects | primary_cluster | decls | rep |
161: |---|---|---|---|---|---|---|---|
162: | 1 | P.M74183 | 214 | 47 | 15 | w357961.w080701 | 24 | project-01:P/M74183.lean |
163: | 2 | P.M10674 | 174 | 15 | 15 | w357961.w903466 | 48 | project-01:P/M10674.lean |
164: | 3 | P.M88122 | 166 | 19 | 15 | w357961.w560912 | 12 | project-01:P/M88122.lean |
165: | 4 | P.M62551 | 133 | 62 | 15 | w357961.w080701 | 39 | project-01:P/M62551.lean |
166: | 5 | P.M68071 | 126 | 57 | 15 | w357961.w080701 | 21 | project-01:P/M68071.lean |
167: | 6 | P.M28661 | 90 | 55 | 15 | w357961.w080701 | 91 | project-01:P/M28661.lean |
168: | 7 | P.M01722 | 83 | 53 | 15 | w357961.w080701.v724198 | 27 | project-01:P/M01722.lean |
169: | 8 | P.M50030 | 77 | 66 | 15 | w357961.w080701.w352282 | 29 | project-01:P/M50030.lean |
170: | 9 | P.M89781 | 77 | 93 | 15 | w357961.w080701 | 22 | project-01:P/M89781.lean |
171: | 10 | P.M71103 | 74 | 18 | 15 | w357961.w560912 | 34 | project-01:P/M71103.lean |
172: | 11 | P.M26091 | 73 | 146 | 15 | w357961.w080701 | 28 | project-01:P/M26091.lean |
173: | 12 | P.M70893 | 72 | 49 | 15 | w357961.w080701.w063112 | 26 | project-01:P/M70893.lean |
174: | 13 | P.M28137 | 72 | 9 | 14 | w357961.w560388.w846893 | 67 | project-01:P/M28137.lean |
175: | 14 | P.M07097 | 71 | 60 | 15 | w357961.w904492.v999155 | 24 | project-01:P/M07097.lean |
176: | 15 | P.M99878 | 69 | 17 | 15 | w357961.w560912 | 24 | project-01:P/M99878.lean |
177: | 16 | P.M78089 | 66 | 70 | 15 | w357961.v746865 | 42 | project-01:P/M78089.lean |
178: | 17 | P.M44118 | 64 | 8 | 14 | w357961.w560388.w846893 | 42 | project-01:P/M44118.lean |
179: | 18 | P.M65867 | 64 | 17 | 15 | w357961.w903466 | 3 | project-01:P/M65867.lean |
180: | 19 | P.M65838 | 63 | 26 | 15 | w357961.w560912 | 8 | project-01:P/M65838.lean |
181: | 20 | P.M88747 | 60 | 59 | 15 | w357961.w080701 | 36 | project-01:P/M88747.lean |
182: 
183: ## w387988
184: 
185: - Modules defining declarations under root: 3215; projects (union mask): 12
186: - Canonical distinct class/inductive/structure/abbrev declarations: 154 (Counter({'abbrev': 78, 'structure': 71, 'inductive': 5}))
187: 
188: Depth-2 sub-namespaces (by variants):
189: 
190: | ns | variants | instances | projects | canonical_decls | modules_primary | kinds |
191: |---|---|---|---|---|---|---|
192: | w387988.w430892 | 527 | 1054 | 2 | 3725 | 83 | {'abbrev': 27, 'def': 674, 'instance': 2, 'lemma': 137, 'structure': 15, 'theorem': 2870} |
193: | w387988.w897473 | 216 | 659 | 6 | 3168 | 115 | {'abbrev': 8, 'def': 602, 'inductive': 2, 'lemma': 622, 'structure': 17, 'theorem': 1917} |
194: | w387988.v622112 | 147 | 147 | 1 | 654 | 147 | {'abbrev': 4, 'def': 69, 'instance': 3, 'lemma': 263, 'structure': 5, 'theorem': 310} |
195: | w387988.w607049 | 135 | 270 | 2 | 580 | 70 | {'abbrev': 5, 'def': 90, 'instance': 1, 'lemma': 79, 'structure': 4, 'theorem': 401} |
196: | w387988.w875162 | 118 | 236 | 2 | 1030 | 19 | {'abbrev': 4, 'def': 269, 'lemma': 215, 'structure': 2, 'theorem': 540} |
197: | w387988.w206840 | 93 | 93 | 1 | 747 | 91 | {'def': 207, 'lemma': 46, 'theorem': 494} |
198: | w387988.w898504 | 85 | 85 | 1 | 741 | 12 | {'abbrev': 1, 'def': 145, 'lemma': 197, 'structure': 3, 'theorem': 395} |
199: | w387988.w007212 | 80 | 80 | 1 | 641 | 79 | {'def': 180, 'inductive': 1, 'lemma': 166, 'theorem': 294} |
200: | w387988.w623502 | 62 | 124 | 2 | 423 | 62 | {'abbrev': 1, 'def': 108, 'lemma': 127, 'structure': 1, 'theorem': 186} |
201: | w387988.w703637 | 53 | 53 | 1 | 576 | 53 | {'def': 190, 'lemma': 139, 'theorem': 247} |
202: | w387988.Integral | 51 | 153 | 3 | 280 | 51 | {'def': 62, 'lemma': 101, 'theorem': 117} |
203: | w387988.w304991 | 33 | 33 | 1 | 280 | 33 | {'def': 89, 'lemma': 70, 'theorem': 121} |
204: | w387988.w530595 | 31 | 34 | 2 | 570 | 6 | {'abbrev': 7, 'def': 107, 'instance': 1, 'lemma': 75, 'structure': 2, 'theorem': 378} |
205: | w387988.w593100 | 23 | 46 | 2 | 160 | 23 | {'def': 58, 'lemma': 46, 'theorem': 56} |
206: | w387988.v752461 | 19 | 19 | 1 | 165 | 19 | {'abbrev': 1, 'def': 23, 'instance': 1, 'lemma': 65, 'structure': 2, 'theorem': 73} |
207: | w387988.w514921 | 13 | 15 | 3 | 97 | 13 | {'def': 68, 'lemma': 17, 'theorem': 12} |
208: | w387988.w902596 | 11 | 11 | 1 | 60 | 11 | {'def': 17, 'lemma': 14, 'theorem': 29} |
209: | w387988.w533159 | 9 | 9 | 1 | 92 | 9 | {'def': 67, 'lemma': 5, 'theorem': 20} |
210: | w387988.w233111 | 8 | 24 | 4 | 78 | 6 | {'def': 19, 'theorem': 59} |
211: | w387988.w167031 | 7 | 14 | 2 | 68 | 7 | {'def': 58, 'lemma': 5, 'theorem': 5} |
212: | w387988.w610544 | 6 | 6 | 1 | 143 | 6 | {'def': 101, 'structure': 3, 'theorem': 39} |
213: | w387988.w804548 | 6 | 6 | 1 | 67 | 3 | {'def': 26, 'theorem': 41} |
214: | w387988.w224247 | 5 | 5 | 1 | 48 | 5 | {'def': 4, 'lemma': 26, 'theorem': 18} |
215: | w387988.w295499 | 5 | 12 | 3 | 87 | 4 | {'def': 53, 'lemma': 32, 'theorem': 2} |
216: | w387988.w321873 | 4 | 4 | 1 | 76 | 4 | {'def': 8, 'theorem': 68} |
217: | w387988.w352182 | 4 | 4 | 1 | 92 | 0 | {'def': 12, 'theorem': 80} |
218: | w387988.w516882 | 4 | 15 | 4 | 47 | 1 | {'def': 7, 'lemma': 29, 'theorem': 11} |
219: | w387988.w648450 | 4 | 6 | 3 | 34 | 2 | {'def': 4, 'lemma': 12, 'structure': 1, 'theorem': 17} |
220: | w387988.w660059 | 4 | 4 | 1 | 44 | 4 | {'def': 3, 'lemma': 40, 'structure': 1} |
221: | w387988.w218170 | 3 | 9 | 3 | 68 | 3 | {'def': 56, 'lemma': 11, 'theorem': 1} |
222: | w387988.w688967 | 3 | 3 | 1 | 55 | 3 | {'def': 5, 'theorem': 50} |
223: | w387988.w054764 | 2 | 4 | 3 | 28 | 2 | {'def': 23, 'theorem': 5} |
224: | w387988.w345138 | 2 | 2 | 1 | 120 | 2 | {'def': 109, 'theorem': 11} |
225: | w387988.w609742 | 2 | 2 | 1 | 18 | 2 | {'def': 1, 'theorem': 17} |
226: | w387988.w624524 | 2 | 2 | 1 | 16 | 2 | {'def': 3, 'theorem': 13} |
227: | w387988.v901288 | 1 | 1 | 1 | 17 | 1 | {'def': 3, 'theorem': 14} |
228: | w387988.w000119 | 1 | 1 | 1 | 9 | 1 | {'theorem': 9} |
229: | w387988.w014623 | 1 | 1 | 1 | 1 | 0 | {'theorem': 1} |
230: | w387988.w018204 | 1 | 2 | 2 | 29 | 1 | {'abbrev': 1, 'def': 4, 'lemma': 24} |
231: | w387988.w023717 | 1 | 1 | 1 | 22 | 1 | {'def': 3, 'lemma': 19} |
232: | w387988.w026628 | 1 | 1 | 1 | 7 | 1 | {'theorem': 7} |
233: | w387988.w037496 | 1 | 3 | 3 | 4 | 1 | {'theorem': 4} |
234: | w387988.w093610 | 1 | 1 | 1 | 5 | 1 | {'theorem': 5} |
235: | w387988.w110877 | 1 | 1 | 1 | 33 | 1 | {'def': 33} |
236: | w387988.w113691 | 1 | 5 | 5 | 58 | 1 | {'def': 58} |
237: | w387988.w135497 | 1 | 1 | 1 | 23 | 1 | {'def': 5, 'lemma': 17, 'structure': 1} |
238: | w387988.w179091 | 1 | 1 | 1 | 6 | 1 | {'theorem': 6} |
239: | w387988.w179665 | 1 | 1 | 1 | 14 | 1 | {'lemma': 7, 'theorem': 7} |
240: | w387988.w188075 | 1 | 1 | 1 | 27 | 1 | {'def': 7, 'theorem': 20} |
241: | w387988.w207825 | 1 | 1 | 1 | 8 | 1 | {'def': 2, 'theorem': 6} |
242: | w387988.w318623 | 1 | 1 | 1 | 33 | 1 | {'def': 5, 'lemma': 28} |
243: | w387988.w327140 | 1 | 1 | 1 | 32 | 1 | {'def': 2, 'lemma': 30} |
244: | w387988.w341667 | 1 | 1 | 1 | 11 | 1 | {'lemma': 11} |
245: | w387988.w356729 | 1 | 1 | 1 | 28 | 1 | {'def': 3, 'lemma': 25} |
246: | w387988.w376084 | 1 | 1 | 1 | 6 | 1 | {'theorem': 6} |
247: | w387988.w380342 | 1 | 1 | 1 | 14 | 1 | {'def': 1, 'theorem': 13} |
248: | w387988.w383321 | 1 | 1 | 1 | 28 | 1 | {'abbrev': 1, 'def': 5, 'theorem': 22} |
249: | w387988.w395741 | 1 | 3 | 3 | 3 | 1 | {'theorem': 3} |
250: | w387988.w398493 | 1 | 1 | 1 | 12 | 1 | {'def': 2, 'theorem': 10} |
251: | w387988.w410670 | 1 | 1 | 1 | 11 | 1 | {'def': 2, 'theorem': 9} |
252: | w387988.w415055 | 1 | 1 | 1 | 34 | 1 | {'abbrev': 1, 'def': 7, 'lemma': 11, 'theorem': 15} |
253: | w387988.w445438 | 1 | 1 | 1 | 34 | 1 | {'theorem': 34} |
254: | w387988.w447816 | 1 | 3 | 3 | 44 | 1 | {'def': 18, 'theorem': 26} |
255: | w387988.w453875 | 1 | 1 | 1 | 10 | 1 | {'def': 4, 'lemma': 6} |
256: | w387988.w473278 | 1 | 1 | 1 | 9 | 1 | {'lemma': 9} |
257: | w387988.w514659 | 1 | 1 | 1 | 15 | 1 | {'def': 1, 'lemma': 13, 'theorem': 1} |
258: | w387988.w551822 | 1 | 1 | 1 | 5 | 1 | {'theorem': 5} |
259: | w387988.w552837 | 1 | 5 | 5 | 41 | 1 | {'def': 41} |
260: | w387988.w556034 | 1 | 1 | 1 | 3 | 1 | {'lemma': 3} |
261: | w387988.w560260 | 1 | 1 | 1 | 19 | 1 | {'theorem': 19} |
262: | w387988.w577672 | 1 | 1 | 1 | 10 | 1 | {'theorem': 10} |
263: | w387988.w628039 | 1 | 1 | 1 | 15 | 1 | {'def': 1, 'lemma': 13, 'theorem': 1} |
264: | w387988.w652107 | 1 | 1 | 1 | 14 | 1 | {'theorem': 14} |
265: | w387988.w715978 | 1 | 1 | 1 | 1 | 0 | {'theorem': 1} |
266: | w387988.w737516 | 1 | 1 | 1 | 25 | 1 | {'lemma': 25} |
267: | w387988.w746386 | 1 | 1 | 1 | 18 | 1 | {'def': 1, 'theorem': 17} |
268: | w387988.w746454 | 1 | 1 | 1 | 33 | 1 | {'def': 2, 'theorem': 31} |
269: | w387988.w763341 | 1 | 1 | 1 | 4 | 1 | {'theorem': 4} |
270: | w387988.w775941 | 1 | 1 | 1 | 11 | 1 | {'def': 1, 'lemma': 10} |
271: | w387988.w799186 | 1 | 3 | 3 | 4 | 1 | {'lemma': 3, 'theorem': 1} |
272: | w387988.w808361 | 1 | 1 | 1 | 3 | 1 | {'def': 1, 'theorem': 2} |
273: | w387988.w813411 | 1 | 1 | 1 | 22 | 1 | {'def': 5, 'theorem': 17} |
274: | w387988.w836867 | 1 | 1 | 1 | 16 | 1 | {'def': 1, 'theorem': 15} |
275: | w387988.w844452 | 1 | 1 | 1 | 10 | 1 | {'lemma': 10} |
276: | w387988.w853692 | 1 | 3 | 3 | 12 | 1 | {'def': 2, 'lemma': 9, 'theorem': 1} |
277: | w387988.w874860 | 1 | 1 | 1 | 3 | 1 | {'theorem': 3} |
278: | w387988.w884543 | 1 | 3 | 3 | 50 | 1 | {'def': 7, 'theorem': 43} |
279: | w387988.w890344 | 1 | 1 | 1 | 12 | 1 | {'def': 1, 'theorem': 11} |
280: | w387988.w901998 | 1 | 1 | 1 | 19 | 1 | {'def': 3, 'theorem': 16} |
281: | w387988.w967435 | 1 | 1 | 1 | 3 | 1 | {'theorem': 3} |
282: 
283: Top 20 hubs defining `w387988`:
284: 
285: | rank | module | indeg | topo | projects | primary_cluster | decls | rep |
286: |---|---|---|---|---|---|---|---|
287: | 1 | P.M25666 | 58 | 10 | 4 | w387988 | 31 | project-06:P/M25666.lean |
288: | 2 | P.M29757 | 57 | 3 | 1 | w387988 | 70 | project-05:P/M29757.lean |
289: | 3 | P.M39924 | 57 | 11 | 1 | w387988.v622112 | 20 | project-04:P/M39924.lean |
290: | 4 | P.M99787 | 47 | 3 | 11 | w387988 | 33 | project-01:P/M99787.lean |
291: | 5 | P.M44924 | 47 | 133 | 2 | w387988.w430892.w671996 | 16 | project-02:P/M44924.lean |
292: | 6 | P.M62182 | 45 | 6 | 1 | w387988 | 31 | project-10:P/M62182.lean |
293: | 7 | P.M60378 | 44 | 140 | 2 | w387988.w430892.w192698 | 19 | project-02:P/M60378.lean |
294: | 8 | P.M48503 | 40 | 139 | 2 | w387988.w430892 | 28 | project-02:P/M48503.lean |
295: | 9 | P.M31420 | 37 | 7 | 4 | w387988 | 32 | project-04:P/M31420.lean |
296: | 10 | P.M01398 | 33 | 9 | 4 | w387988 | 21 | project-07:P/M01398.lean |
297: | 11 | P.M66912 | 32 | 11 | 3 | w387988 | 11 | project-04:P/M66912.lean |
298: | 12 | P.M09629 | 31 | 129 | 4 | w387988.w897473 | 23 | project-03:P/M09629.lean |
299: | 13 | P.M58766 | 31 | 7 | 1 | w387988.w007212 | 38 | project-10:P/M58766.lean |
300: | 14 | P.M40439 | 30 | 11 | 3 | w387988 | 2 | project-04:P/M40439.lean |
301: | 15 | P.M46938 | 30 | 127 | 1 | w387988.w898504 | 50 | project-03:P/M46938.lean |
302: | 16 | P.M95130 | 30 | 3 | 7 | w387988 | 48 | project-01:P/M95130.lean |
303: | 17 | P.M22568 | 29 | 4 | 7 | w387988 | 53 | project-01:P/M22568.lean |
304: | 18 | P.M65979 | 29 | 4 | 10 | w387988 | 11 | project-01:P/M65979.lean |
305: | 19 | P.M26446 | 26 | 6 | 1 | w387988 | 21 | project-10:P/M26446.lean |
306: | 20 | P.M45519 | 26 | 143 | 2 | w387988.w430892 | 12 | project-02:P/M45519.lean |
307: 
308: ## Sub-namespace dependency edges (depth<=3, top 80)
309: 
310: | src_cluster | dst_cluster | distinct_src_modules |
311: |---|---|---|
312: | w387988 | w387988 | 2861 |
313: | w387988.v622112 | w387988.v622112 | 275 |
314: | w357961.w534253.w357961 | w357961.w534253.w357961 | 228 |
315: | w357961.w080701 | w357961.w080701 | 227 |
316: | w387988.w897473 | w387988.w897473 | 210 |
317: | w387988.w206840 | w387988.w206840 | 177 |
318: | w883580.Field.v690086 | w357961.w080701 | 168 |
319: | w387988.v622112 | w387988 | 163 |
320: | w387988.w007212 | w387988.w007212 | 149 |
321: | w883580 | w357961.w080701 | 133 |
322: | w387988.w623502 | w387988.w623502 | 120 |
323: | w920300.w296662.w565755 | w357961.w560388 | 109 |
324: | w387988.w607049 | w387988.w607049 | 105 |
325: | w920300.w296662.w565755 | w357961.w080701 | 103 |
326: | w387988.w703637 | w387988.w703637 | 100 |
327: | w357961.w560388.w846893 | w357961.w560388.w846893 | 93 |
328: | w387988.Integral | w387988.Integral | 93 |
329: | w357961.v174784 | w357961.v174784 | 81 |
330: | w439130.v850939.w270966 | w387988 | 76 |
331: | w357961.v810778 | w357961.v810778 | 73 |
332: | w920300.w296662.w565755 | w357961.w903466 | 72 |
333: | w387988.w430892 | w387988.w430892 | 71 |
334: | w357961.w560388.w779380 | w357961.w560388.w779380 | 65 |
335: | w387988 | w439130.v262029.v131027 | 61 |
336: | w387988.w304991 | w387988.w304991 | 60 |
337: | w357961.v810778.v900361 | w357961.v810778.v900361 | 58 |
338: | w920300.w296662.w565755 | w357961.w075803.w593988 | 56 |
339: | w883580.Field.v690086 | w357961.w534253.w357961 | 55 |
340: | w357961 | w357961 | 53 |
341: | w883580 | w357961.w534253.w357961 | 51 |
342: | w387988.v752461 | w387988.v752461 | 49 |
343: | w387988.w206840 | w387988 | 48 |
344: | w883580.Field.v690086 | w357961.w560912 | 45 |
345: | w883580.Cone | w357961.w534253.w357961 | 44 |
346: | w883580 | w357961.w560912 | 43 |
347: | w357961.w560912 | w357961.w560912 | 41 |
348: | w387988.w607049.w618655 | w387988.w607049.w618655 | 41 |
349: | w387988.w593100 | w387988.w593100 | 40 |
350: | w357961.w075803.v232698 | w357961.w075803.v232698 | 39 |
351: | w357961.w560388 | w357961.w560388 | 39 |
352: | w357961.w080701.v887503 | w357961.w080701.v887503 | 35 |
353: | w439130.w276051.w430892 | w387988.w430892 | 34 |
354: | w439130.w906888.w682013 | w357961.w560912 | 34 |
355: | w920300.v477383 | w357961.w080701 | 34 |
356: | w357961.w080701.v645675 | w357961.w080701.v645675 | 33 |
357: | w357961.v622112 | w357961.v622112 | 32 |
358: | w387988.w898504.w363232 | w387988.w898504.w363232 | 30 |
359: | w883580.Field.v690086 | w357961.w080701.w063112 | 30 |
360: | w357961.w080701.v887503 | w357961.w080701 | 29 |
361: | w883580.Cone | w357961.w080701 | 29 |
362: | w387988.v752461 | w387988 | 28 |
363: | w000636 | w387988 | 27 |
364: | w387988.w607049.w618655 | w439130.V.w618655 | 27 |
365: | w883580.Field.v690086 | w357961.w080701.w352282 | 27 |
366: | w387988.w875162 | w387988.w875162 | 26 |
367: | w439130.w564828 | w357961.w560388.w846893 | 26 |
368: | w461327.E | w387988 | 26 |
369: | w357961.w080701 | w357961.w560912 | 25 |
370: | w357961.w080701.w565168 | w357961.w080701.w565168 | 25 |
371: | w883580 | w357961.w904492 | 24 |
372: | w357961.w080701.w181844 | w357961.w080701.w181844 | 23 |
373: | w387988.w607049.w782690 | w387988.w607049.w782690 | 23 |
374: | w439130.v262029.v131027 | w387988 | 23 |
375: | w920300.w296662.w565755 | w357961.w322504 | 23 |
376: | w387988.w430892.w642734 | w387988.w430892.w642734 | 22 |
377: | w883580 | w357961.v622112 | 22 |
378: | w920300.v477383 | w357961.w560912 | 22 |
379: | w920300.w296662.w565755 | w357961.w560388.w248723 | 22 |
380: | w357961.w080701.w565168 | w357961.w080701 | 21 |
381: | w439130.v447140.v804606 | w357961.w560388.w846893 | 21 |
382: | w883580 | w357961.w080701.v724198 | 21 |
383: | w387988.w430892.w870462 | w387988.w430892.w870462 | 20 |
384: | w439130.w276051.w242242 | w387988 | 20 |
385: | w439130.w873140 | w357961.w560388.w779380 | 20 |
386: | w920300.w296662.w565755 | w357961.w080701.w052702 | 20 |
387: | w357961.w080701.v645675 | w357961.w080701 | 19 |
388: | w357961.w534253.w357961 | w357961.w080701 | 19 |
389: | w403962.w560503 | w357961.w560388.w846893 | 19 |
390: | w883580 | w357961.w080701.w063112 | 19 |
391: | w387988.w430892 | w387988.w607049 | 18 |
392: 
393: Full edge list: `index/core_edges.tsv`.
394: 
395: ## Export boundary (top 20 per consumer x core root)
396: 
397: ### primary `w439130` -> defining `w357961`
398: 
399: | rank | module | importers | indeg | topo | primary_cluster | rep |
400: |---|---|---|---|---|---|---|
401: | 1 | P.M28137 | 45 | 72 | 9 | w357961.w560388.w846893 | project-01:P/M28137.lean |
402: | 2 | P.M44118 | 41 | 64 | 8 | w357961.w560388.w846893 | project-01:P/M44118.lean |
403: | 3 | P.M14500 | 33 | 54 | 6 | w357961.w560388.w846893 | project-01:P/M14500.lean |
404: | 4 | P.M81211 | 30 | 54 | 10 | w357961.w560388.w846893 | project-01:P/M81211.lean |
405: | 5 | P.M88122 | 27 | 166 | 19 | w357961.w560912 | project-01:P/M88122.lean |
406: | 6 | P.M10674 | 22 | 174 | 15 | w357961.w903466 | project-01:P/M10674.lean |
407: | 7 | P.M58801 | 21 | 38 | 18 | w357961.w560388.w846893 | project-01:P/M58801.lean |
408: | 8 | P.M04901 | 17 | 23 | 11 | w357961.w560388.w846893 | project-01:P/M04901.lean |
409: | 9 | P.M67784 | 15 | 22 | 124 | w357961.w560388.w846893 | project-01:P/M67784.lean |
410: | 10 | P.M78089 | 14 | 66 | 70 | w357961.v746865 | project-01:P/M78089.lean |
411: | 11 | P.M11882 | 12 | 39 | 78 | w357961.w075803.w352097 | project-01:P/M11882.lean |
412: | 12 | P.M99878 | 11 | 69 | 17 | w357961.w560912 | project-01:P/M99878.lean |
413: | 13 | P.M42316 | 11 | 15 | 0 | w357961.w560388.w846893 | project-01:P/M42316.lean |
414: | 14 | P.M80197 | 9 | 19 | 165 | w357961.w080701.w551233 | project-01:P/M80197.lean |
415: | 15 | P.M08473 | 9 | 13 | 17 | w357961.w560388.w846893 | project-01:P/M08473.lean |
416: | 16 | P.M34780 | 8 | 10 | 121 | w357961.w560388.w846893 | project-01:P/M34780.lean |
417: | 17 | P.M39212 | 7 | 17 | 0 | w357961 | project-01:P/M39212.lean |
418: | 18 | P.M19582 | 7 | 15 | 10 | w357961.w560388.w846893 | project-01:P/M19582.lean |
419: | 19 | P.M78307 | 7 | 12 | 76 | w357961.w927660 | project-01:P/M78307.lean |
420: | 20 | P.M11504 | 7 | 11 | 187 | w357961.w560388 | project-01:P/M11504.lean |
421: 
422: ### primary `w439130` -> defining `w387988`
423: 
424: | rank | module | importers | indeg | topo | primary_cluster | rep |
425: |---|---|---|---|---|---|---|
426: | 1 | P.M31420 | 9 | 37 | 7 | w387988 | project-04:P/M31420.lean |
427: | 2 | P.M52362 | 7 | 9 | 123 | w387988.w897473 | project-03:P/M52362.lean |
428: | 3 | P.M65979 | 6 | 29 | 4 | w387988 | project-01:P/M65979.lean |
429: | 4 | P.M12838 | 6 | 9 | 126 | w387988.w897473.w260052 | project-03:P/M12838.lean |
430: | 5 | P.M06321 | 5 | 8 | 127 | w387988.w897473.w187995 | project-03:P/M06321.lean |
431: | 6 | P.M09985 | 5 | 6 | 127 | w387988.w897473.w861408 | project-03:P/M09985.lean |
432: | 7 | P.M29757 | 4 | 57 | 3 | w387988 | project-05:P/M29757.lean |
433: | 8 | P.M99787 | 4 | 47 | 3 | w387988 | project-01:P/M99787.lean |
434: | 9 | P.M35897 | 4 | 7 | 126 | w387988.w897473.w494505 | project-03:P/M35897.lean |
435: | 10 | P.M29282 | 4 | 4 | 8 | w387988.w890344 | project-08:P/M29282.lean |
436: | 11 | P.M95130 | 3 | 30 | 3 | w387988 | project-01:P/M95130.lean |
437: | 12 | P.M24059 | 3 | 7 | 143 | w387988.w430892.w578328 | project-02:P/M24059.lean |
438: | 13 | P.M05909 | 3 | 6 | 3 | w387988 | project-01:P/M05909.lean |
439: | 14 | P.M46960 | 3 | 4 | 130 | w387988.w897473.w302933 | project-03:P/M46960.lean |
440: | 15 | P.M75014 | 3 | 4 | 5 | w387988 | project-05:P/M75014.lean |
441: | 16 | P.M02597 | 3 | 3 | 10 | w387988 | project-04:P/M02597.lean |
442: | 17 | P.M08280 | 3 | 3 | 143 | w387988.w430892 | project-02:P/M08280.lean |
443: | 18 | P.M80944 | 3 | 3 | 126 | w387988.w897473.w022811 | project-04:P/M80944.lean |
444: | 19 | P.M38282 | 2 | 21 | 125 | w387988.w897473 | project-03:P/M38282.lean |
445: | 20 | P.M43764 | 2 | 14 | 126 | w387988.w897473 | project-03:P/M43764.lean |
446: 
447: ### primary `w920300` -> defining `w357961`
448: 
449: | rank | module | importers | indeg | topo | primary_cluster | rep |
450: |---|---|---|---|---|---|---|
451: | 1 | P.M74183 | 146 | 214 | 47 | w357961.w080701 | project-01:P/M74183.lean |
452: | 2 | P.M10674 | 122 | 174 | 15 | w357961.w903466 | project-01:P/M10674.lean |
453: | 3 | P.M62551 | 97 | 133 | 62 | w357961.w080701 | project-01:P/M62551.lean |
454: | 4 | P.M68071 | 73 | 126 | 57 | w357961.w080701 | project-01:P/M68071.lean |
455: | 5 | P.M89781 | 66 | 77 | 93 | w357961.w080701 | project-01:P/M89781.lean |
456: | 6 | P.M88122 | 62 | 166 | 19 | w357961.w560912 | project-01:P/M88122.lean |
457: | 7 | P.M28661 | 60 | 90 | 55 | w357961.w080701 | project-01:P/M28661.lean |
458: | 8 | P.M65867 | 59 | 64 | 17 | w357961.w903466 | project-01:P/M65867.lean |
459: | 9 | P.M21443 | 57 | 59 | 175 | w357961.w560388 | project-01:P/M21443.lean |
460: | 10 | P.M27881 | 56 | 58 | 38 | w357961.w075803.w593988 | project-01:P/M27881.lean |
461: | 11 | P.M22305 | 52 | 56 | 59 | w357961.w080701 | project-01:P/M22305.lean |
462: | 12 | P.M26091 | 46 | 73 | 146 | w357961.w080701 | project-01:P/M26091.lean |
463: | 13 | P.M70893 | 45 | 72 | 49 | w357961.w080701.w063112 | project-01:P/M70893.lean |
464: | 14 | P.M50030 | 38 | 77 | 66 | w357961.w080701.w352282 | project-01:P/M50030.lean |
465: | 15 | P.M71103 | 38 | 74 | 18 | w357961.w560912 | project-01:P/M71103.lean |
466: | 16 | P.M07097 | 37 | 71 | 60 | w357961.w904492.v999155 | project-01:P/M07097.lean |
467: | 17 | P.M99878 | 37 | 69 | 17 | w357961.w560912 | project-01:P/M99878.lean |
468: | 18 | P.M01722 | 33 | 83 | 53 | w357961.w080701.v724198 | project-01:P/M01722.lean |
469: | 19 | P.M73837 | 33 | 47 | 128 | w357961.w080701.v887503 | project-01:P/M73837.lean |
470: | 20 | P.M94734 | 32 | 47 | 95 | w357961.w080701.v155653 | project-01:P/M94734.lean |
471: 
472: ### primary `w920300` -> defining `w387988`
473: 
474: - none
475: 
476: ## Classes and inductives (canonical, distinct)
477: 
478: ### w357961
479: 
480: - `class` `w357961.v767560` @ project-01:P/M44698.lean:13 :: class v767560 (X : Type*) [MetricSpace X] : Prop extends CompleteSpace X where w323410 : ∀ x y : X, ∃ m : X, ∀ z, dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4
481: - `class` `w357961.v810778.Val` @ project-01:P/M77116.lean:15 :: class Val where a : ℕ w229600 : Type [fin : Fintype w229600] var : w229600 → ℕ φ : w229600 → (Fin a → F) → SignType × ℤ attribute [instance] Val.fin
482: - `class` `w357961.w058570.IsDense` @ project-01:P/M79179.lean:13 :: class w058570.IsDense {K : Type} [Field K] (W : w058570 K) : Prop where dense : ∀ (ι : Type) [Fintype ι], W.M.w056596 W.v160903 ι = Set.univ w641148 : ∃ α : K, α ≠ 0 ∧ α ≠ 1
483: - `class` `w357961.w075803.w593988` @ project-01:P/M27881.lean:12 :: class w593988 (X : Type*) extends MetricSpace X, Zero X, MulAction ℝ≥0 X where box : X → X → X w530770 : X → X → ℝ w044525 : ∀ x y, w530770 x y = w530770 y x w375710 : ∀ x y, dist x y ^ 2 = w530770 x x + w530770 y y - 2 * w530770 x y zero_s
484: - `class` `w357961.w529494` @ project-01:P/M01175.lean:33 :: class w529494 (L : Type*) [Lattice L] extends w919496 L where rank : ℝ shift : ℝ → L ≃o L shift_add : ∀ s t a, shift (s + t) a = shift s (shift t a) w439090 : ∀ s a, val (shift s a) = val a + s * rank base : L w823633 : val base = 0 w944690
485: - `class` `w357961.w694147` @ project-01:P/M01175.lean:29 :: class w694147 (L : Type*) extends CompleteLattice L, w919496 L where val_bot : val (⊥ : L) = 0
486: - `class` `w357961.w855532` @ project-01:P/M64137.lean:13 :: class w855532 (N : Type) where size : N → ℕ two_le : ∀ n, 2 ≤ size n
487: - `class` `w357961.w903466` @ project-01:P/M70436.lean:13 :: class w903466 (X : Type*) [MetricSpace X] extends Zero X, MulAction ℝ≥0 X where zero_smul' : ∀ x : X, (0 : ℝ≥0) • x = 0 w889043 : ∀ (a : ℝ≥0) (x y : X), dist (a • x) (a • y) = a * dist x y w373261 : ∀ (a b : ℝ≥0) (x : X), dist (a • x) (b • 
488: - `class` `w357961.w919496` @ project-01:P/M01175.lean:13 :: class w919496 (L : Type*) [Lattice L] where val : L → ℝ w391512 : ∀ a b, val (a ⊔ b) + val (a ⊓ b) = val a + val b strict : StrictMono val up : ∀ a : ℕ → L, Monotone a → BddAbove (Set.range fun n => val (a n)) → ∃ b, (∀ n, a n ≤ b) ∧ Tendst
489: - `inductive` `w357961.v174784.v776857` @ project-01:P/M51586.lean:13 :: inductive v776857 {M : w322504.{0} ℚ} (B : Set (M.Sub Unit)) : ∀ (ι : Type) [Fintype ι], M.Sub ι → Prop
490: - `inductive` `w357961.v174784.w142066.w651222` @ project-01:P/M39054.lean:25 :: inductive w651222 (L : Type) : Type
491: - `inductive` `w357961.v174784.w229177.v645707` @ project-01:P/M14708.lean:49 :: inductive v645707 : ρ.Sub μ → ρ'.Sub μ → Prop
492: - `inductive` `w357961.v174784.w229177.w897359` @ project-01:P/M14708.lean:45 :: inductive w897359 : ρ.Sub ν → ρ'.Sub ν → Prop
493: - `inductive` `w357961.v174784.w256928.w003027` @ project-01:P/M84136.lean:144 :: inductive w003027 (ρ : w256928 r) (ρ' : w256928 r') {w568087 : Type} [Fintype w568087] (b₀ : w568087 → R) : ∀ (ι : Type) [Fintype ι], ρ.Sub ι → ρ'.Sub ι → Prop
494: - `inductive` `w357961.v412880.v425721` @ project-01:P/M73617.lean:113 :: private inductive v425721 (P : Type) : Type
495: - `inductive` `w357961.v746865.w332342` @ project-01:P/M56815.lean:21 :: inductive w332342 : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → (ι → ℝ) → (ι → ℕ) → ℝ≥0∞ → ℝ → Prop
496: - `inductive` `w357961.v747052.v968609` @ project-01:P/M52415.lean:80 :: inductive v968609 (𝒰 : Set (M.Sub Unit)) : ∀ (ι : Type) [Fintype ι], M.Sub ι → Prop
497: - `inductive` `w357961.v982146.v973332` @ project-01:P/M11853.lean:15 :: inductive v973332 (M : v747052.{u} R) : Type u
498: - `inductive` `w357961.w075803.v921748` @ project-01:P/M68977.lean:13 :: inductive v921748
499: - `inductive` `w357961.w080701.Span` @ project-01:P/M02210.lean:14 :: inductive Span (S : M.F → M.F → Prop) : M.F → M.F → Prop
500: - `inductive` `w357961.w080701.Top.w745122` @ project-01:P/M04517.lean:55 :: inductive w745122 : w467740 p → M.F → Prop
501: - `inductive` `w357961.w080701.w326995.v114051` @ project-01:P/M33747.lean:28 :: inductive v114051 : Type
502: - `inductive` `w357961.w080701.w631581.v208099` @ project-01:P/M43126.lean:17 :: inductive v208099 : v287062 a → H → Prop
503: - `inductive` `w357961.w080701.w695525.v893965` @ project-01:P/M68587.lean:14 :: inductive v893965 (T : ∀ l : Λ, v501792 D n η l) (E : w131897 → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
504: - `inductive` `w357961.w534253.w357961.w080701.w695525.v893965` @ project-zilber-pink:P/M80103.lean:26 :: inductive v893965 (T : ∀ l : Λ, v501792 D n η l) (E : w131897 → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
505: - `inductive` `w357961.w534253.w357961.w560388.Cone` @ project-zilber-pink:P/M47776.lean:49 :: inductive Cone {L : Type} [w694147 L] (gen : Set (w560912 L)) : w560912 L → Prop
506: - `inductive` `w357961.w534253.w357961.w560388.w558297.v893965` @ project-zilber-pink:P/M18411.lean:15 :: inductive v893965 (D : v873289 W) (E : w131897 → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
507: - `inductive` `w357961.w534253.w357961.w560388.w911996.v893965` @ project-zilber-pink:P/M57676.lean:159 :: private inductive v893965 (S : w911996 D) (n : ℕ) (E : w131897 → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
508: - `inductive` `w357961.w560388.Cone` @ project-01:P/M30832.lean:44 :: inductive Cone {L : Type} [w694147 L] (gen : Set (w560912 L)) : w560912 L → Prop
509: - `inductive` `w357961.w560388.w558297.v893965` @ project-01:P/M75256.lean:12 :: inductive v893965 (D : v873289 W) (E : w131897 → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
510: - `inductive` `w357961.w560388.w667447` @ project-01:P/M41727.lean:137 :: inductive w667447 (V : Type)
511: - `inductive` `w357961.w560388.w689164` @ project-01:P/M41727.lean:13 :: inductive w689164 (α : Type)
512: - `inductive` `w357961.w560388.w911996.v893965` @ project-01:P/M82133.lean:111 :: private inductive v893965 (S : w911996 D) (n : ℕ) (E : w131897 → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
513: - `inductive` `w357961.w756613` @ project-01:P/M90956.lean:66 :: inductive w756613 (R : Type) [CommRing R] (A : Type) : ∀ (ι : Type) [Fintype ι], Type 1
514: - `inductive` `w357961.w773256.w916145` @ project-01:P/M65603.lean:19 :: inductive w916145 (A : v746865) : (v463352 A →₀ ℤ) → ℝ → Prop
515: - `inductive` `w357961.w801853` @ project-01:P/M90956.lean:74 :: inductive w801853 (R : Type) [CommRing R] (A : Type) : ∀ (ι : Type) [Fintype ι], Type 1
516: - `inductive` `w357961.w904492.w151658.w250793` @ project-01:P/M13905.lean:33 :: inductive w250793 : K[X] → ℕ → Prop
517: 
518: ### w387988
519: 
520: - `inductive` `w387988.w007212.w594332` @ project-10:P/M72228.lean:13 :: inductive w594332 where
521: - `inductive` `w387988.w477102` @ project-05:P/M33931.lean:11 :: inductive w477102 : ℕ → Type
522: - `inductive` `w387988.w880666` @ project-05:P/M33931.lean:14 :: inductive w880666 : ℕ → Type
523: - `inductive` `w387988.w897473.w466848.w997197` @ project-03:P/M51891.lean:14 :: inductive w997197 (z : v294081 L F) (gen : ℕ → Set L) : ℕ → ℕ → L → Prop
524: - `inductive` `w387988.w897473.w730643` @ project-03:P/M85351.lean:21 :: private inductive w730643 (S : v100803 R M L) (wt : J → M → ℤ) : (M → ℤ) → ℝ → ℕ → MvPolynomial J R → Prop
525: 
526: All structure/abbrev declarations (and the above) with full signatures: `index/core_declarations.tsv`.
527: All declarations in hub/boundary modules: `index/core_exported_signatures.tsv`.
528: Q imports/leaves per selected module: `index/core_q_usage.tsv`.
529: 

---

## Assistant

_Thinking:_

Analyzing namespace anomalies and self-nested module structure for project-zilber-pink versus project-01.

_Thinking:_

Investigating duplicated namespace wrappers and lemma-heavy cluster patterns across projects.

_Thinking:_

Distinguishing per-file namespace clusters from major cross-project clusters and selecting hub files for bottom-up review.

_Thinking:_

Defining the sampling strategy and module set for curation while constraining scope to canonical variants.

_Thinking:_

Refining the symbol scope and naming approach for selected modules while balancing completeness against file size.

**Tool: shell**

**Input:**
```json
{
  "command": "python3 - << 'PY'\nimport csv, collections\nhubs=list(csv.DictReader(open('index/core_hubs.tsv'), delimiter='\\t'))\nbnd=list(csv.DictReader(open('index/core_boundary.tsv'), delimiter='\\t'))\nsigs=list(csv.DictReader(open('index/core_exported_signatures.tsv'), delimiter='\\t'))\nbymod=collections.defaultdict(list)\nfor r in sigs: bymod[r['module']].append(r)\ndef summ(mods,label):\n    decls=[d for m in mods for d in bymod.get(m,[])]\n    kinds=collections.Counter(d['kind'] for d in decls)\n    leaves={d['base_name'] for d in decls}\n    fulls={d['full_name'] for d in decls}\n    obfleaves={d['base_name'] for d in decls if d['base_name'][:1] in 'vw' and len(d['base_name'])==7}\n    print(f\"{label}: mods={len(set(mods))} decls={len(decls)} kinds={dict(kinds)} distinct_full={len(fulls)} obf_leaves={len(obfleaves)} readable_leaves={len(leaves)-len(obfleaves)}\")\n    return set(mods)\nh10=summ([r['module'] for r in hubs if int(r['rank'])<=10], \"hubs top10/root\")\nh20=summ([r['module'] for r in hubs if int(r['rank'])<=20], \"hubs top20/root\")\nb5=summ(sorted({r['module'] for r in bnd if int(r['rank'])<=5}), \"boundary top5/pair union\")\nb10=summ(sorted({r['module'] for r in bnd if int(r['rank'])<=10}), \"boundary top10/pair union\")\nsumm(sorted(h10|b5), \"top10hubs + top5bnd\")\nsumm(sorted(h20|b10), \"top20hubs + top10bnd\")\n# class modules w357961\nprint(\"class modules:\", sorted({r['module'] for r in csv.DictReader(open('index/core_declarations.tsv'), delimiter='\\t') if r['kind']=='class'}))\n# per hub decl counts top20\nfor r in hubs:\n    if int(r['rank'])<=10: print(r['root'], r['rank'], r['module'], r['kinds'])\nPY"
}
```

hubs top10/root: mods=20 decls=648 kinds={'theorem': 374, 'def': 251, 'structure': 7, 'abbrev': 1, 'lemma': 15} distinct_full=648 obf_leaves=622 readable_leaves=10
hubs top20/root: mods=40 decls=1217 kinds={'theorem': 685, 'def': 497, 'structure': 10, 'abbrev': 1, 'lemma': 24} distinct_full=1217 obf_leaves=1158 readable_leaves=17
boundary top5/pair union: mods=15 decls=393 kinds={'theorem': 326, 'def': 55, 'structure': 2, 'lemma': 9, 'abbrev': 1} distinct_full=393 obf_leaves=382 readable_leaves=6
boundary top10/pair union: mods=28 decls=749 kinds={'theorem': 567, 'def': 148, 'structure': 7, 'abbrev': 3, 'class': 1, 'lemma': 23} distinct_full=749 obf_leaves=699 readable_leaves=11
top10hubs + top5bnd: mods=28 decls=843 kinds={'def': 273, 'structure': 8, 'theorem': 537, 'lemma': 24, 'abbrev': 1} distinct_full=843 obf_leaves=816 readable_leaves=10
top20hubs + top10bnd: mods=53 decls=1409 kinds={'def': 519, 'structure': 13, 'theorem': 849, 'abbrev': 3, 'class': 1, 'lemma': 24} distinct_full=1409 obf_leaves=1332 readable_leaves=18
class modules: ['P.M01175', 'P.M27881', 'P.M44698', 'P.M64137', 'P.M70436', 'P.M77116', 'P.M79179']
w357961 1 P.M74183 theorem=24
w357961 2 P.M10674 theorem=48
w357961 3 P.M88122 theorem=12
w357961 4 P.M62551 def=1,theorem=38
w357961 5 P.M68071 theorem=21
w357961 6 P.M28661 def=17,structure=3,theorem=71
w357961 7 P.M01722 theorem=27
w357961 8 P.M50030 theorem=29
w357961 9 P.M89781 abbrev=1,structure=1,theorem=20
w357961 10 P.M71103 theorem=34
w387988 1 P.M25666 def=31
w387988 2 P.M29757 def=70
w387988 3 P.M39924 def=19,structure=1
w387988 4 P.M99787 def=1,lemma=14,theorem=18
w387988 5 P.M44924 def=2,lemma=1,theorem=13
w387988 6 P.M62182 def=31
w387988 7 P.M60378 theorem=19
w387988 8 P.M48503 def=27,structure=1
w387988 9 P.M31420 def=32
w387988 10 P.M01398 def=20,structure=1


---

## Assistant

_Thinking:_

Assessing naming scope and data quality by comparing leaf counts, evaluating mechanical theorem naming with confidence labels, and investigating generated def declarations via sample file reads.

Scope check: top-10 hubs + top-5 boundary = 28 modules / 843 declarations — comparable to Q's 539 named leaves. Now reading hub sources bottom-up to learn what these clusters actually do.

**Tool: shell**

**Input:**
```json
{
  "command": "python3 - << 'PY'\nimport csv\nrows=list(csv.DictReader(open('index/core_exported_signatures.tsv'), delimiter='\\t'))\n# pick modules of interest, print signatures only (compact)\ninterest=['P.M01175','P.M70436','P.M44698','P.M77116','P.M64137','P.M79179']\n# M01175 etc may not be in sig modules (not hub/boundary top) -> query DB instead below\nprint(\"in sigs:\", {m: sum(1 for r in rows if r['module']==m) for m in interest})\nPY\nls Arithmetic/project-01/src/P/M01175.lean Arithmetic/project-01/src/P/M70436.lean Arithmetic/project-01/src/P/M44698.lean Arithmetic/project-01/src/P/M77116.lean Arithmetic/project-01/src/P/M64137.lean Arithmetic/project-01/src/P/M79179.lean 2>&1; wc -l Arithmetic/project-01/src/P/M01175.lean Arithmetic/project-01/src/P/M70436.lean Arithmetic/project-01/src/P/M44698.lean Arithmetic/project-01/src/P/M77116.lean"
}
```

in sigs: {'P.M01175': 0, 'P.M70436': 0, 'P.M44698': 0, 'P.M77116': 0, 'P.M64137': 0, 'P.M79179': 0}
Arithmetic/project-01/src/P/M01175.lean
Arithmetic/project-01/src/P/M44698.lean
Arithmetic/project-01/src/P/M64137.lean
Arithmetic/project-01/src/P/M70436.lean
Arithmetic/project-01/src/P/M77116.lean
Arithmetic/project-01/src/P/M79179.lean
      42 Arithmetic/project-01/src/P/M01175.lean
      36 Arithmetic/project-01/src/P/M70436.lean
      17 Arithmetic/project-01/src/P/M44698.lean
      61 Arithmetic/project-01/src/P/M77116.lean
     156 total


---

## Assistant

_Thinking:_



**Tool: read**

**Input:**
```json
{
  "path": "Arithmetic/project-01/src/P/M01175.lean"
}
```

Read file Arithmetic/project-01/src/P/M01175.lean, lines 1-42
1: module
2: 
3: public import Mathlib
4: 
5: @[expose] public section
6: 
7: open Filter Topology MeasureTheory
8: open scoped NNReal ENNReal BigOperators
9: noncomputable section
10: namespace w357961
11: universe u
12: 
13: class w919496 (L : Type*) [Lattice L] where
14:   val : L → ℝ
15:   w391512 : ∀ a b, val (a ⊔ b) + val (a ⊓ b) = val a + val b
16:   strict : StrictMono val
17:   up : ∀ a : ℕ → L, Monotone a → BddAbove (Set.range fun n => val (a n)) →
18:     ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => val (a n)) atTop (𝓝 (val b))
19:   down : ∀ a : ℕ → L, Antitone a → BddBelow (Set.range fun n => val (a n)) →
20:     ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => val (a n)) atTop (𝓝 (val b))
21: export w919496 (val)
22: 
23: namespace w919496
24: variable {L : Type*} [Lattice L] [w919496 L]
25: def rel (a b : L) : ℝ := val a - val (a ⊓ b)
26: def v560712 (a b : L) : ℝ := val (a ⊔ b) - val (a ⊓ b)
27: end w919496
28: 
29: class w694147 (L : Type*) extends CompleteLattice L, w919496 L where
30:   val_bot : val (⊥ : L) = 0
31: def v296260 (L : Type*) [w694147 L] : ℝ := val (⊤ : L)
32: 
33: class w529494 (L : Type*) [Lattice L] extends w919496 L where
34:   rank : ℝ
35:   shift : ℝ → L ≃o L
36:   shift_add : ∀ s t a, shift (s + t) a = shift s (shift t a)
37:   w439090 : ∀ s a, val (shift s a) = val a + s * rank
38:   base : L
39:   w823633 : val base = 0
40:   w944690 : ∀ s, 0 ≤ s → base ≤ shift s base
41: 
42: end w357961

**Tool: read**

**Input:**
```json
{
  "path": "Arithmetic/project-01/src/P/M70436.lean"
}
```

Read file Arithmetic/project-01/src/P/M70436.lean, lines 1-36
1: module
2: 
3: public import P.M08252
4: 
5: @[expose] public section
6: 
7: open Filter Topology MeasureTheory
8: open scoped NNReal ENNReal BigOperators
9: noncomputable section
10: namespace w357961
11: universe u
12: 
13: class w903466 (X : Type*) [MetricSpace X] extends Zero X, MulAction ℝ≥0 X where
14:   zero_smul' : ∀ x : X, (0 : ℝ≥0) • x = 0
15:   w889043 : ∀ (a : ℝ≥0) (x y : X), dist (a • x) (a • y) = a * dist x y
16:   w373261 : ∀ (a b : ℝ≥0) (x : X), dist (a • x) (b • x) = |(a:ℝ) - b| * dist x 0
17: 
18: namespace w903466
19: variable {X : Type*} [MetricSpace X] [w903466 X]
20: def w225675 (x : X) : ℝ := dist x 0
21: def w530770 (x y : X) : ℝ := (w225675 x ^ 2 + w225675 y ^ 2 - dist x y ^ 2) / 2
22: variable [v767560 X]
23: def box (x y : X) : X := (2 : ℝ≥0) • v767560.mid x y
24: scoped infixl:65 " ⊞₂ " => box
25: structure w062227 (K : Set X) : Prop where
26:   zero : (0 : X) ∈ K
27:   smul : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K
28:   box : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K
29:   add : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, w530770 z (x ⊞₂ y) = w530770 z x + w530770 z y
30: def w478944 (n n' z : X) : Prop := w530770 z n + w530770 z n' = 0
31: def w502595 (x : ℕ → X) : ℕ → X
32:   | 0 => 0
33:   | n + 1 => w502595 x n ⊞₂ x n
34: end w903466
35: 
36: end w357961

**Tool: read**

**Input:**
```json
{
  "path": "Arithmetic/project-01/src/P/M44698.lean"
}
```

Read file Arithmetic/project-01/src/P/M44698.lean, lines 1-17
1: module
2: 
3: public import Mathlib
4: 
5: @[expose] public section
6: 
7: open Filter Topology MeasureTheory
8: open scoped NNReal ENNReal BigOperators
9: noncomputable section
10: namespace w357961
11: universe u
12: 
13: class v767560 (X : Type*) [MetricSpace X] : Prop extends CompleteSpace X where
14:   w323410 : ∀ x y : X, ∃ m : X, ∀ z,
15:     dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4
16: 
17: end w357961

**Tool: read**

**Input:**
```json
{
  "path": "Arithmetic/project-01/src/P/M77116.lean"
}
```

Read file Arithmetic/project-01/src/P/M77116.lean, lines 1-61
1: module
2: 
3: public import P.M74047
4: 
5: @[expose] public section
6: 
7: namespace w357961.v810778
8: open Finset w933934 Classical
9: open w552359 (v188849)
10: open W (F)
11: open Comp (w843220)
12: open Fintype (card)
13: noncomputable section
14: 
15: class Val where
16:   a : ℕ
17:   w229600 : Type
18:   [fin : Fintype w229600]
19:   var : w229600 → ℕ
20:   φ : w229600 → (Fin a → F) → SignType × ℤ
21: attribute [instance] Val.fin
22: 
23: @[reducible] def Val.v509967 : Val := ⟨0, Empty, nofun, nofun⟩
24: def Val.v364617 (V : Val) (D lo hi : ℕ) : Prop := ∀ t : V.w229600, lo ≤ V.var t ∧ V.var t < hi ∧ ∀ v, |(V.φ t v).2| ≤ D
25: def Val.v753664 (V : Val) (i : ℕ) {κ : Type} (ψ : (κ → F) → SignType × ℤ) : Prop :=
26:   ∃ (t : V.w229600) (e : κ ↪ Fin V.a), V.var t = i ∧ ∀ v, V.φ t v = ψ fun k => v (e k)
27: def Val.Le (V V' : Val) : Prop := ∀ t : V.w229600, V'.v753664 (V.var t) (V.φ t)
28: 
29: section
30: variable [V : Val]
31: abbrev w574571 := Fin 3 ⊕ Fin V.a
32: abbrev w107230 := ((Fin 3 → F) → SignType) ⊕ V.w229600 × (F → F) × (Fin V.a → F → F)
33: def w107230.ev (f : w107230) (v : w574571 → F) : w654877 :=
34:   f.elim (fun s => (s fun t => v (.inl t) : SignType)) fun c =>
35:     if c.2.1 (v (.inl 0)) = 1 then mono (V.var c.1) (V.φ c.1 fun k => c.2.2 k (v (.inr k))) else 1
36: 
37: def w516496 {ι : Type} (s : ℕ) (Φ : (ι → F) → w654877) : Prop :=
38:   ∃ (A w915899 : Type) (_ : Fintype A) (_ : Fintype w915899) (arg : w915899 → w574571 → ι ⊕ A) (rel : w915899 → w107230),
39:     card A ≤ s ∧ card w915899 ≤ s ∧ ∀ x, Φ x = ∑ a : A → F, ∏ c, (rel c).ev fun t => Sum.elim x a (arg c t)
40: 
41: def w851932 {T : ℕ} {ι : Type} (s : ℕ) (Θ : (v188849 T → ι → F) → w654877) : Prop :=
42:   ∃ (A w915899 : Type) (_ : Fintype A) (_ : Fintype w915899) (arg : w915899 → w574571 → v188849 T × (ι ⊕ A)) (rel : w915899 → w107230),
43:     card A ≤ s ∧ card w915899 ≤ s ∧ ∀ x, Θ x = ∑ u : v188849 T → A → F, ∏ g, ∏ c, (rel c).ev fun t =>
44:       Sum.elim (x (g + (arg c t).1)) (u (g + (arg c t).1)) (arg c t).2
45: 
46: def w379299 {T : ℕ} {ι I : Type} (s α : ℕ) (Φ : I → (v188849 T → ι → F) → w654877) : Prop :=
47:   ∃ (D : Type) (_ : Fintype D) (Θ : (v188849 T → D ⊕ ι → F) → w654877) (d : I → v188849 T → D → F), card D ≤ α ∧ w851932 s Θ ∧
48:     ∀ i x, Θ (fun g => Sum.elim (d i g) (x g)) = Φ i x
49: abbrev w152878 {T : ℕ} {ι : Type} (s α : ℕ) (Φ : (v188849 T → ι → F) → w654877) : Prop := w379299 s α fun _ : Unit => Φ
50: 
51: abbrev w689164 (l : ℕ) := v188849 l → F
52: def w101355 {ι : Type} {l : ℕ} (s : ℕ) (f : (ι → w689164 l) → w654877) : Prop :=
53:   w516496 s fun x : ι × v188849 l → F => f fun i p => x (i, p)
54: end
55: 
56: abbrev w646382 {ι : Type} (s : ℕ) (Φ : (ι → F) → w654877) : Prop := @w516496 Val.v509967 ι s Φ
57: def w523590 {ι κ : Type} (s : ℕ) (g : (ι → F) → κ → F) : Prop :=
58:   w646382 s fun x : ι ⊕ κ → F => v777704 ((fun k => x (.inr k)) = g fun i => x (.inl i))
59: 
60: end
61: end w357961.v810778

---

## Assistant

_Thinking:_

Analyzing lattice definitions with real-valued valuation, relative and interval rank, and shift action to identify w560912 L.

**Tool: read**

**Input:**
```json
{
  "path": "Arithmetic/project-01/src/P/M88122.lean"
}
```

Read file Arithmetic/project-01/src/P/M88122.lean, lines 1-56
1: module
2: 
3: public import P.M71103
4: 
5: @[expose] public section
6: 
7: open Filter Topology MeasureTheory Set
8: open scoped NNReal ENNReal BigOperators
9: noncomputable section
10: namespace w357961
11: namespace w560912
12: open w903466 v767560
13: variable {L : Type*} [w694147 L] (hm : v296260 L = 1)
14: include hm
15: 
16: theorem w432460 (x : w560912 L) : x.w219048.v463997 = 0 := by rw [w219048, w669734, hm]; ring
17: 
18: theorem w859308 (x : w560912 L) (c : ℝ) : (x.v933416 c).w219048 = x.w219048 := by
19:   rw [w219048, w219048, w028171, w669734, hm]; congr 1; ring
20: 
21: theorem w549154 (x : w560912 L) : x.w219048.w219048 = x.w219048 := w859308 hm x _
22: 
23: theorem w988900 (c : ℝ) : (const c : w560912 L).w219048 = 0 := by
24:   rw [← w787464, w859308 hm, w219048, w745794, neg_zero, w352774]
25: 
26: theorem w401340 (x y : w560912 L) : w530770 x.w219048 y.w219048 = w530770 x y - x.v463997 * y.v463997 := by
27:   rw [show y.w219048 = y.v933416 (-y.v463997) from rfl, w744319, w432460 hm, w219048, w129695]; ring
28: 
29: theorem w643623 (x : w560912 L) : w225675 x.w219048 ^ 2 = w225675 x ^ 2 - x.v463997 ^ 2 := by
30:   rw [← w206583, ← w206583, w401340 hm, sq]
31: 
32: theorem w633724 (x y : w560912 L) : dist x y ^ 2 = dist x.w219048 y.w219048 ^ 2 + (x.v463997 - y.v463997) ^ 2 := by
33:   rw [v758105, v758105, w643623 hm, w643623 hm, w401340 hm]; ring
34: 
35: theorem w473092 (x y : w560912 L) : dist x.w219048 y.w219048 ≤ dist x y :=
36:   (sq_le_sq₀ dist_nonneg dist_nonneg).1 (by rw [w633724 hm x y]; exact le_add_of_nonneg_right (sq_nonneg _))
37: 
38: theorem w026391 (x : w560912 L) (c : ℝ) : w225675 x.w219048 ≤ dist x (const c) := by
39:   have := w473092 hm x (const c)
40:   rwa [w988900 hm] at this
41: 
42: theorem w257955 (x : w560912 L) : w225675 x.w219048 ≤ w225675 x := w026391 hm x 0
43: 
44: theorem w663079 (x : w560912 L) (c : ℝ) : dist x (const c) ^ 2 = w225675 x.w219048 ^ 2 + (x.v463997 - c) ^ 2 := by
45:   rw [w633724 hm, w988900 hm, w727818, hm, mul_one, w225675]
46: 
47: theorem w695728 (x y : w560912 L) :
48:     w225675 (mid x y).w219048 ^ 2 ≤ (w225675 x.w219048 ^ 2 + w225675 y.w219048 ^ 2) / 2 - dist x.w219048 y.w219048 ^ 2 / 4 := by
49:   have cn := w773463 x y (const ((x.v463997 + y.v463997) / 2)) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
50:   rw [dist_comm _ x, dist_comm _ y, dist_comm, w663079 hm, w663079 hm, w663079 hm,
51:     w633724 hm x y] at cn
52:   rw [mid]
53:   nlinarith [sq_nonneg ((w281695 x y (1 / 2)).v463997 - (x.v463997 + y.v463997) / 2)]
54: 
55: end w560912
56: end w357961

**Tool: read**

**Input:**
```json
{
  "path": "Arithmetic/project-01/src/P/M74183.lean"
}
```

Read file Arithmetic/project-01/src/P/M74183.lean, lines 1-187
1: module
2: 
3: public import P.M17797
4: 
5: @[expose] public section
6: 
7: open MeasureTheory
8: open scoped BigOperators
9: noncomputable section
10: namespace w357961.w080701
11: variable {Γ Δ Θ : Type}
12: 
13: theorem w824000 (I : Finset v642603) : w369767 (w886509 I) := by
14:   refine ⟨w063112.w977788 I, fun c => ?_⟩
15:   rw [← w063112.w629870 I c, map_measureReal_apply (w063112.w357407 I) MeasurableSet.of_discrete]
16:   rfl
17: 
18: theorem w369767.w205776 [Fintype Γ] {E : w131897 → Γ} (h : w369767 E) (g : w328301) : w369767 (w205776 g E) :=
19:   ⟨h.1.w205776 g, fun c => (w428642 g (h.1.comp (· = c))).trans (h.2 c)⟩
20: 
21: theorem w369767.comp [Fintype Γ] [Fintype Δ] {E : w131897 → Γ} (h : w369767 E) {f : Γ → Δ} (hf : v527728 f) :
22:     w369767 (f ∘ E) := by
23:   classical
24:   refine ⟨h.1.comp f, fun c => (w063112.w134808 h (f · = c)).trans ?_⟩
25:   have hΓ : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨E 0⟩).ne'
26:   have hΔ : (Fintype.card Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨c⟩).ne'
27:   rw [w932335.v780494, div_eq_div_iff hΓ hΔ, one_mul, ← hf c, Nat.cast_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]
28: 
29: theorem w546029 [Fintype Γ] [Fintype Δ] (e : Γ ≃ Δ) : v527728 e := fun c => by
30:   have : Unique {a // e a = c} :=
31:     ⟨⟨⟨e.symm c, e.apply_symm_apply c⟩⟩, fun a => Subtype.ext (e.eq_symm_apply.2 a.2)⟩
32:   rw [Nat.card_unique, one_mul, Fintype.card_congr e]
33: 
34: theorem w904530 [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] (f : Γ →+ Δ)
35:     (hf : Function.Surjective f) : v527728 f := fun c => by
36:   classical
37:   rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_univ (α := Γ),
38:     Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ) fun _ _ => Finset.mem_univ _,
39:     Finset.sum_congr rfl fun c' _ => AddMonoidHom.card_fiber_eq_of_mem_range f (hf c') (hf c),
40:     Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
41: 
42: namespace w063112
43: theorem w523873 [Fintype Γ] [Fintype Δ] {E : w131897 → Γ} (h : w369767 E) (e : Γ ≃ Δ) : w369767 fun ω => e (E ω) :=
44:   h.comp (w546029 e)
45: 
46: theorem w880111 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') (P : Γ → Prop) (Q : Δ → Prop) :
47:     v780494 (fun ω => P (Z ω) ∧ Q (Z' ω)) = v780494 (fun ω => P (Z ω)) * v780494 fun ω => Q (Z' ω) := by
48:   classical
49:   obtain ⟨s, hs⟩ := w620169 h.1
50:   obtain ⟨t, ht⟩ := w620169 h.2.1
51:   rw [w744597 (h.1.v908891 h.2.1) (fun x => P x.1 ∧ Q x.2) (s := s ×ˢ t) fun ω => Finset.mem_product.2 ⟨hs ω, ht ω⟩,
52:     w744597 h.1 P hs, w744597 h.2.1 Q ht, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.filter_product]
53:   refine Finset.sum_congr (by congr) fun x _ => ?_
54:   rw [← h.2.2]
55:   exact w262259 fun ω => Prod.ext_iff
56: 
57: theorem w656511 (Z : w131897 → Γ) : w704569 Z Z := fun _ _ e => e
58: theorem w918754 (Z : w131897 → Γ) (Z' : w131897 → Δ) : w704569 Z (v908891 Z Z') := fun _ _ e => congrArg Prod.fst e
59: theorem w240671 (Z : w131897 → Γ) (Z' : w131897 → Δ) : w704569 Z' (v908891 Z Z') := fun _ _ e => congrArg Prod.snd e
60: 
61: theorem w812984 [Fintype Γ] [Fintype Δ] {E : w131897 → Γ} {E' : w131897 → Δ} (h : w369767 (v908891 E E')) : w369767 E := by
62:   refine ⟨h.1.w966344 (w918754 E E'), fun c => ?_⟩
63:   have hΔ : (Fintype.card Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨E' 0⟩).ne'
64:   rw [← w266787 (h.1.w966344 (w240671 E E')) (A := fun ω => E ω = c) (h.1.comp (·.1 = c)) (s := Finset.univ)
65:     fun _ _ => Finset.mem_univ _,
66:     Finset.sum_congr rfl fun z _ => (w262259 fun ω => and_comm.trans Prod.ext_iff.symm).trans (h.2 (c, z)),
67:     Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul, mul_one_div,
68:     div_mul_cancel_right₀ hΔ, one_div]
69: 
70: theorem w949131 [Fintype Γ] [Fintype Δ] {E : w131897 → Γ} {E' : w131897 → Δ} (h : w369767 (v908891 E E')) : w369767 E' :=
71:   w812984 (w523873 h (Equiv.prodComm Γ Δ))
72: end w063112
73: 
74: theorem w250976 [Fintype Γ] [Fintype Δ] {E : w131897 → Γ} {E' : w131897 → Δ} :
75:     w369767 (v908891 E E') ↔ w369767 E ∧ w369767 E' ∧ Indep E E' := by
76:   have card : (1 : ℝ) / Fintype.card (Γ × Δ) = 1 / Fintype.card Γ * (1 / Fintype.card Δ) := by
77:     rw [Fintype.card_prod, Nat.cast_mul, one_div_mul_one_div]
78:   constructor
79:   · intro h
80:     have h₁ := w063112.w812984 h
81:     have h₂ := w063112.w949131 h
82:     refine ⟨h₁, h₂, h₁.1, h₂.1, fun c z => ?_⟩
83:     rw [h₁.2, h₂.2, ← card, ← h.2 (c, z)]
84:     exact w063112.w262259 fun ω => (Prod.mk_inj).symm
85:   · rintro ⟨h₁, h₂, h⟩
86:     refine ⟨h₁.1.v908891 h₂.1, fun c => ?_⟩
87:     rw [card, ← h₁.2 c.1, ← h₂.2 c.2, ← h.2.2]
88:     exact w063112.w262259 fun ω => Prod.ext_iff
89: 
90: theorem w834876 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
91:     {E : ∀ α, w131897 → Γ α} : w369767 (fun ω α => E α ω) ↔ (∀ α, w369767 (E α)) ∧ w380137 E := by
92:   have card : (1 : ℝ) / Fintype.card (∀ α, Γ α) = ∏ α, (1 : ℝ) / Fintype.card (Γ α) := by simp
93:   constructor
94:   · intro h
95:     have h₁ : ∀ α, w369767 (E α) := fun α => w063112.w812984 (w063112.w523873 h (Equiv.piSplitAt α Γ))
96:     refine ⟨h₁, fun α => (h₁ α).1, fun c => ?_⟩
97:     rw [Finset.prod_congr rfl fun α _ => (h₁ α).2 (c α), ← card, ← h.2 c]
98:     exact w063112.w262259 fun ω => funext_iff.symm
99:   · rintro ⟨h₁, h⟩
100:     refine ⟨Loc.v361912 h.1, fun c => ?_⟩
101:     rw [card, ← Finset.prod_congr rfl fun α _ => (h₁ α).2 (c α), ← h.2]
102:     exact w063112.w262259 fun ω => funext_iff
103: 
104: theorem Indep.symm {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') : Indep Z' Z :=
105:   ⟨h.2.1, h.1, fun z c => by rw [mul_comm, ← h.2.2]; exact w063112.w262259 fun ω => and_comm⟩
106: 
107: theorem Indep.w205776 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') (g : w328301) : Indep (w205776 g Z) (w205776 g Z') := by
108:   refine ⟨h.1.w205776 g, h.2.1.w205776 g, fun c z => ?_⟩
109:   have e := w428642 g ((h.1.v908891 h.2.1).comp fun x => x.1 = c ∧ x.2 = z)
110:   have e₁ := w428642 g (h.1.comp (· = c))
111:   have e₂ := w428642 g (h.2.1.comp (· = z))
112:   exact e.trans ((h.2.2 c z).trans (congrArg₂ (· * ·) e₁ e₂).symm)
113: 
114: theorem Indep.mono {Γ' Δ' : Type} {Z : w131897 → Γ} {Z' : w131897 → Δ} {Y : w131897 → Γ'} {Y' : w131897 → Δ'} (h : Indep Z Z')
115:     (hY : w704569 Y Z) (hY' : w704569 Y' Z') : Indep Y Y' := by
116:   refine ⟨h.1.w966344 hY, h.2.1.w966344 hY', fun c z => ?_⟩
117:   obtain ⟨P, hP⟩ := w063112.w016047 (Z := Z) (A := fun ω => Y ω = c) fun ω ω' e => congrArg (· = c) (hY ω ω' e)
118:   obtain ⟨Q, hQ⟩ := w063112.w016047 (Z := Z') (A := fun ω => Y' ω = z) fun ω ω' e => congrArg (· = z) (hY' ω ω' e)
119:   rw [hP, hQ, ← w063112.w880111 h]
120:   exact w063112.w262259 fun ω => by rw [congrFun hP ω, congrFun hQ ω]
121: 
122: theorem w188743 {Z : w131897 → Γ} {Z' : w131897 → Δ} {I I' : Finset v642603} (h : DependsOn Z (I : Set v642603))
123:     (h' : DependsOn Z' (I' : Set v642603)) (hd : Disjoint I I') : Indep Z Z' :=
124:   ⟨⟨I, h⟩, ⟨I', h'⟩, fun c z => w063112.w473642 (w063112.w366782 h (w063112.w733382 Z (· = c)))
125:     (w063112.w366782 h' (w063112.w733382 Z' (· = z))) hd⟩
126: 
127: theorem Indep.v084743 {Z₁ : w131897 → Γ} {Z₂ : w131897 → Δ} {Z₃ : w131897 → Θ} (h : Indep Z₁ (v908891 Z₂ Z₃)) (h' : Indep Z₂ Z₃) :
128:     Indep (v908891 Z₁ Z₂) Z₃ ∧ Indep Z₂ (v908891 Z₁ Z₃) := by
129:   have all : ∀ a b c, v780494 (fun ω => Z₁ ω = a ∧ v908891 Z₂ Z₃ ω = (b, c)) =
130:       v780494 (fun ω => Z₁ ω = a) * (v780494 (fun ω => Z₂ ω = b) * v780494 fun ω => Z₃ ω = c) := fun a b c => by
131:     rw [h.2.2, ← h'.2.2]
132:     exact congrArg _ (w063112.w262259 fun ω => Prod.ext_iff)
133:   have h₂ := h.mono (w063112.w656511 Z₁) (w063112.w918754 Z₂ Z₃)
134:   have h₃ := h.mono (w063112.w656511 Z₁) (w063112.w240671 Z₂ Z₃)
135:   refine ⟨⟨h.1.v908891 h'.1, h'.2.1, fun ⟨a, b⟩ c => ?_⟩, h'.1, h.1.v908891 h'.2.1, fun b ⟨a, c⟩ => ?_⟩
136:   · simp only [Prod.mk.injEq] at all ⊢
137:     rw [h₂.2.2, mul_assoc, ← all]
138:     exact w063112.w262259 fun ω => and_assoc
139:   · simp only [Prod.mk.injEq] at all ⊢
140:     rw [h₃.2.2, mul_left_comm, ← all]
141:     exact w063112.w262259 fun ω => and_left_comm
142: 
143: theorem Indep.w381272 [Fintype Γ] {E : w131897 → Γ} {Z : w131897 → Δ} (hE : w369767 E) (h : Indep E Z) (e : Δ → Γ ≃ Γ) :
144:     w369767 (fun ω => e (Z ω) (E ω)) ∧ Indep (fun ω => e (Z ω) (E ω)) Z := by
145:   have loc : Loc fun ω => e (Z ω) (E ω) := (h.1.v908891 h.2.1).comp fun x => e x.2 x.1
146:   have w802733 : ∀ c z, v780494 (fun ω => e (Z ω) (E ω) = c ∧ Z ω = z) = 1 / Fintype.card Γ * v780494 fun ω => Z ω = z := by
147:     intro c z
148:     rw [← hE.2 ((e z).symm c), ← h.2.2]
149:     exact w063112.w262259 fun ω => and_congr_left fun hz => by rw [hz, Equiv.eq_symm_apply]
150:   have w405995 : w369767 fun ω => e (Z ω) (E ω) := by
151:     refine ⟨loc, fun c => ?_⟩
152:     obtain ⟨s, hs⟩ := w063112.w620169 h.2.1
153:     rw [← w063112.w266787 h.2.1 (A := fun ω => e (Z ω) (E ω) = c) (loc.comp (· = c)) fun ω _ => hs ω,
154:       Finset.sum_congr rfl fun z _ => (w063112.w262259 fun ω => and_comm).trans (w802733 c z),
155:       ← Finset.mul_sum, w063112.w710407 h.2.1 hs, mul_one]
156:   exact ⟨w405995, loc, h.2.1, fun c z => by rw [w802733, w405995.2]⟩
157: 
158: namespace w063112
159: theorem w902886 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, w131897 → Γ α} {I : σ → Finset v642603}
160:     (h : ∀ α, DependsOn (Z α) (I α : Set v642603)) (hd : Pairwise fun α β => Disjoint (I α) (I β)) : w380137 Z := by
161:   classical
162:   refine ⟨fun α => ⟨I α, h α⟩, fun c => ?_⟩
163:   have key : ∀ s : Finset σ, v780494 (fun ω => ∀ α ∈ s, Z α ω = c α) = ∏ α ∈ s, v780494 fun ω => Z α ω = c α := by
164:     intro s
165:     induction s using Finset.induction_on with
166:     | empty => simpa using w147101 fun _ => trivial
167:     | insert α s hα ih =>
168:       have dep : DependsOn (fun ω => ∀ β ∈ s, Z β ω = c β) ((s.biUnion I : Finset v642603) : Set v642603) :=
169:         fun ω ω' e => propext (forall₂_congr fun β hβ => by
170:           rw [h β fun n hn => e n (Finset.mem_biUnion.2 ⟨β, hβ, hn⟩)])
171:       rw [Finset.prod_insert hα, ← ih, ← w473642 (w366782 (h α) (w733382 _ (· = c α))) dep
172:         ((Finset.disjoint_biUnion_right ..).2 fun β hβ => hd fun e => hα (e ▸ hβ))]
173:       exact w262259 fun ω => Finset.forall_mem_insert ..
174:   simpa using key Finset.univ
175: 
176: theorem w846984 {Z : w131897 → Γ} (h : Loc Z) (g : w328301) : w294322 (w205776 g Z) Z := fun c => w428642 g (h.comp (· = c))
177: 
178: theorem w664926 [Fintype Γ] {E E' : w131897 → Γ} (h : w369767 E) (h' : w369767 E') : w294322 E E' :=
179:   fun c => (h.2 c).trans (h'.2 c).symm
180: 
181: theorem w083852 {Z Y : w131897 → Γ} {Z' Y' : w131897 → Δ} (h : Indep Z Z') (h' : Indep Y Y') (l : w294322 Z Y)
182:     (l' : w294322 Z' Y') : w294322 (v908891 Z Z') (v908891 Y Y') := fun ⟨c, z⟩ => by
183:   simp only [Prod.mk.injEq]
184:   rw [h.2.2, h'.2.2, l, l']
185: end w063112
186: 
187: end w357961.w080701

**Tool: read**

**Input:**
```json
{
  "path": "Arithmetic/project-01/src/P/M27881.lean"
}
```

Read file Arithmetic/project-01/src/P/M27881.lean, lines 1-191
1: module
2: 
3: public import P.M84332
4: 
5: @[expose] public section
6: 
7: open Filter Topology Asymptotics MeasureTheory
8: open scoped NNReal BigOperators
9: 
10: namespace w357961.w075803
11: 
12: class w593988 (X : Type*) extends MetricSpace X, Zero X, MulAction ℝ≥0 X where
13:   box : X → X → X
14:   w530770 : X → X → ℝ
15:   w044525 : ∀ x y, w530770 x y = w530770 y x
16:   w375710 : ∀ x y, dist x y ^ 2 = w530770 x x + w530770 y y - 2 * w530770 x y
17:   zero_smul' : ∀ x : X, (0 : ℝ≥0) • x = 0
18:   w335579 : ∀ (t : ℝ≥0) x y, w530770 (t • x) y = t * w530770 x y
19:   w445646 : ∀ z x y, w530770 z x + w530770 z y ≤ w530770 z (box x y)
20:   w661912 : ∀ x y, box x y = box y x
21:   w360789 : ∀ x, box x 0 = x
22:   w658576 : ∀ (t : ℝ≥0) x y, t • box x y = box (t • x) (t • y)
23:   w293002 : ∀ (s t : ℝ≥0) (x : X), box (s • x) (t • x) = (s + t) • x
24:   w666272 : ∀ x y, w530770 (box x y) (box x y) = w530770 x x + w530770 y y + 2 * w530770 x y
25:   w353840 : ∀ x y y', dist (box x y) (box x y') ≤ dist y y'
26: 
27: export w593988 (w530770)
28: infixl:65 " ⊞ " => w593988.box
29: 
30: noncomputable abbrev w225675 {X : Type*} [w593988 X] (x : X) : ℝ := dist x 0
31: 
32: section w725101
33: variable {Y : Type*} [MetricSpace Y] [w903466 Y] [v767560 Y]
34: theorem w757738 (x y : Y) : w903466.w530770 x y = w903466.w530770 y x := w903466.w044525 x y
35: theorem w222326 (x y : Y) : dist x y ^ 2 = w903466.w530770 x x + w903466.w530770 y y - 2 * w903466.w530770 x y := by
36:   rw [w903466.w206583, w903466.w206583, w903466.v758105]
37: theorem w090086 (t : ℝ≥0) (x y : Y) : w903466.w530770 (t • x) y = t * w903466.w530770 x y := w903466.w126598 t x y
38: theorem w675547 (x y : Y) : w903466.box x y = w903466.box y x := w903466.w661912 x y
39: theorem w145691 (x : Y) : w903466.box x 0 = x := w903466.w360789 x
40: theorem w390349 (t : ℝ≥0) (x y : Y) : t • w903466.box x y = w903466.box (t • x) (t • y) :=
41:   w903466.w658576 t x y
42: theorem w949865 (s t : ℝ≥0) (x : Y) : w903466.box (s • x) (t • x) = (s + t) • x :=
43:   w903466.w224828 s t x
44: theorem w739568 (x y : Y) : w903466.w530770 (w903466.box x y) (w903466.box x y) =
45:     w903466.w530770 x x + w903466.w530770 y y + 2 * w903466.w530770 x y := by
46:   rw [w903466.w206583, w903466.w206583, w903466.w206583, w903466.w909958]
47: theorem w966168 (x y y' : Y) : dist (w903466.box x y) (w903466.box x y') ≤ dist y y' := by
48:   simpa only [dist_self, zero_add] using w903466.w933315 x y x y'
49: end w725101
50: 
51: @[reducible] noncomputable def w593988.v052705 {Y : Type*} [MetricSpace Y] [w903466 Y] [v767560 Y] (S : Set Y)
52:     (h0 : (0 : Y) ∈ S) (hs : ∀ (t : ℝ≥0), ∀ x ∈ S, t • x ∈ S) (hb : ∀ x ∈ S, ∀ y ∈ S, w903466.box x y ∈ S) :
53:     w593988 S where
54:   toMetricSpace := Subtype.metricSpace
55:   zero := ⟨0, h0⟩
56:   smul t x := ⟨t • x.1, hs t x.1 x.2⟩
57:   one_smul x := Subtype.ext (one_smul ℝ≥0 x.1)
58:   mul_smul s t x := Subtype.ext (mul_smul s t x.1)
59:   box x y := ⟨w903466.box x.1 y.1, hb _ x.2 _ y.2⟩
60:   w530770 x y := w903466.w530770 x.1 y.1
61:   w044525 x y := w757738 x.1 y.1
62:   w375710 x y := w222326 x.1 y.1
63:   zero_smul' x := Subtype.ext (w903466.zero_smul' x.1)
64:   w335579 t x y := w090086 t x.1 y.1
65:   w445646 z x y := w903466.w828581 z.1 x.1 y.1
66:   w661912 x y := Subtype.ext (w675547 x.1 y.1)
67:   w360789 x := Subtype.ext (w145691 x.1)
68:   w658576 t x y := Subtype.ext (w390349 t x.1 y.1)
69:   w293002 s t x := Subtype.ext (w949865 s t x.1)
70:   w666272 x y := w739568 x.1 y.1
71:   w353840 x y y' := w966168 x.1 y.1 y'.1
72: 
73: namespace w593988
74: variable {X : Type*} [w593988 X]
75: @[simp] theorem w386092 (x : X) : w530770 0 x = 0 := by
76:   rw [← zero_smul' x, w335579, NNReal.coe_zero, zero_mul]
77: @[simp] theorem w935995 (x : X) : w530770 x 0 = 0 := by rw [w044525, w386092]
78: theorem w803044 (x : X) : w225675 x ^ 2 = w530770 x x := by
79:   rw [w375710, w935995, w935995, mul_zero, add_zero, sub_zero]
80: @[simp] theorem w575622 (t : ℝ≥0) : t • (0 : X) = 0 := by
81:   rw [← zero_smul' (0 : X), ← mul_smul, mul_zero]
82: theorem w760490 (t : ℝ≥0) (x y : X) : w530770 x (t • y) = t * w530770 x y := by rw [w044525, w335579, w044525]
83: theorem w360990 (x y : X) : w530770 x y = (w225675 x ^ 2 + w225675 y ^ 2 - dist x y ^ 2) / 2 := by
84:   rw [w803044, w803044, w375710]
85:   ring
86: theorem w248048 (x y : X) : |w530770 x y| ≤ w225675 x * w225675 y := by
87:   have h₁ : dist x y ≤ w225675 x + w225675 y := dist_triangle_right x y 0
88:   have h₂ : |w225675 x - w225675 y| ≤ dist x y := abs_dist_sub_le x y 0
89:   have h₃ := pow_le_pow_left₀ dist_nonneg h₁ 2
90:   have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
91:   rw [sq_abs] at h₄
92:   rw [w360990, abs_le]
93:   constructor <;> linarith
94: theorem v039638 (t : ℝ≥0) (x y : X) : dist (t • x) (t • y) = t * dist x y := by
95:   rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, w375710, w375710]
96:   simp only [w335579, w760490]
97:   ring
98: theorem w889675 (t : ℝ≥0) (x : X) : w225675 (t • x) = t * w225675 x := by
99:   rw [w225675, w225675, ← v039638, w575622]
100: theorem w800711 (s t : ℝ≥0) (x : X) : dist (s • x) (t • x) = |(s : ℝ) - t| * w225675 x := by
101:   rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, sq_abs, w375710, w803044]
102:   simp only [w335579, w760490]
103:   ring
104: theorem w735373 (x y y' : X) : w530770 x y - w530770 x y' ≤ w225675 x * dist y y' := by
105:   have w278090 : ∀ t : ℝ≥0, t * (2 * (w530770 x y - w530770 x y' - w225675 x * dist y y')) ≤
106:       w530770 y y + 2 * w225675 y * dist y y' + dist y y' ^ 2 := fun t => by
107:     have h₁ := pow_le_pow_left₀ dist_nonneg (dist_triangle (t • x) y y') 2
108:     have h₂ : dist (t • x) y ≤ t * w225675 x + w225675 y := w889675 t x ▸ dist_triangle_right (t • x) y 0
109:     have h₃ := mul_le_mul_of_nonneg_right h₂ (dist_nonneg (x := y) (y := y'))
110:     have h₄ : 0 ≤ w530770 y' y' := w803044 y' ▸ sq_nonneg _
111:     rw [add_sq, w375710 (t • x) y, w375710 (t • x) y', w335579 t x y, w335579 t x y'] at h₁
112:     linarith
113:   by_contra h
114:   have hpos : 0 < 2 * (w530770 x y - w530770 x y' - w225675 x * dist y y') := by linarith
115:   obtain ⟨t, ht⟩ := exists_nat_gt
116:     ((w530770 y y + 2 * w225675 y * dist y y' + dist y y' ^ 2) / (2 * (w530770 x y - w530770 x y' - w225675 x * dist y y')))
117:   rw [div_lt_iff₀ hpos] at ht
118:   exact absurd (w278090 t) (not_le.2 ht)
119: theorem w266899 (x x' y y' : X) : dist (x ⊞ y) (x' ⊞ y') ≤ dist x x' + dist y y' := by
120:   refine (dist_triangle _ (x' ⊞ y) _).trans (add_le_add ?_ (w353840 x' y y'))
121:   rw [w661912 x y, w661912 x' y]
122:   exact w353840 y x x'
123: theorem w919409 (x y : X) : dist x (x ⊞ y) ≤ w225675 y := by
124:   simpa only [w360789, dist_comm (0 : X) y] using w353840 x 0 y
125: theorem v990159 (z x y : X) : dist z ((1 / 2 : ℝ≥0) • (x ⊞ y)) ^ 2 ≤
126:     (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
127:   have h := w445646 z x y
128:   simp only [w375710, w335579, w760490, w666272]
129:   push_cast
130:   linarith
131: theorem w491093 : Continuous fun p : X × X => w530770 p.1 p.2 := by
132:   simp only [w360990]
133:   fun_prop
134: theorem w327532 : Continuous fun p : X × X => p.1 ⊞ p.2 := by
135:   refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
136:   refine squeeze_zero (fun _ => dist_nonneg) (fun q => w266899 q.1 p.1 q.2 p.2) ?_
137:   exact (by fun_prop : Continuous fun q : X × X => dist q.1 p.1 + dist q.2 p.2).tendsto' p 0 (by simp)
138: theorem w629375 : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
139:   refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
140:   refine squeeze_zero (fun _ => dist_nonneg) (fun q => dist_triangle _ (q.1 • p.2) _) ?_
141:   simp only [v039638, w800711]
142:   exact (by fun_prop : Continuous fun q : ℝ≥0 × X =>
143:     q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * w225675 p.2).tendsto' p 0 (by simp)
144: end w593988
145: 
146: structure w420173 (X : Type*) [w593988 X] (ι : Type*) [Fintype ι] (Γ : ι → ι → ℝ) where
147:   comb : (ι → ℝ≥0) → X
148:   w952185 : ∀ a b, comb (a + b) = comb a ⊞ comb b
149:   w872667 : ∀ (t : ℝ≥0) a, comb (t • a) = t • comb a
150:   w538123 : ∀ a b, w530770 (comb a) (comb b) = ∑ i, ∑ j, (a i : ℝ) * Γ i j * b j
151: 
152: namespace w420173
153: variable {X : Type*} [w593988 X] {ι : Type*} [Fintype ι] {Γ : ι → ι → ℝ} (c : w420173 X ι Γ)
154: theorem w551830 : c.comb 0 = 0 := by
155:   rw [← w593988.zero_smul' (c.comb 0), ← c.w872667, smul_zero]
156: theorem w350101 (a b : ι → ℝ≥0) :
157:     dist (c.comb a) (c.comb b) ^ 2 = ∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j) := by
158:   rw [w593988.w375710, two_mul]
159:   nth_rw 2 [w593988.w044525 (c.comb a) (c.comb b)]
160:   simp only [c.w538123, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
161:   exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
162: theorem w395322 : Continuous c.comb := by
163:   refine continuous_iff_continuousAt.2 fun b => tendsto_iff_dist_tendsto_zero.2 ?_
164:   have h : (fun a => dist (c.comb a) (c.comb b)) =
165:       fun a => √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j)) := by
166:     funext a
167:     rw [← c.w350101, Real.sqrt_sq dist_nonneg]
168:   rw [h]
169:   exact (by fun_prop : Continuous fun a : ι → ℝ≥0 =>
170:     √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j))).tendsto' b 0 (by simp)
171: theorem w207127 {κ : Type*} [Fintype κ] (b : κ → ℝ≥0) (e : κ → ι → ℝ≥0) (a : ι → ℝ≥0) :
172:     w530770 (c.comb (∑ k, b k • e k)) (c.comb a) = ∑ k, b k * w530770 (c.comb (e k)) (c.comb a) := by
173:   simp only [c.w538123, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_sum, NNReal.coe_mul,
174:     Finset.sum_mul, Finset.mul_sum, mul_assoc]
175:   exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
176: theorem w079297 {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ → ι → ℝ≥0) :
177:     ∃ c' : w420173 X κ fun k l => w530770 (c.comb (e k)) (c.comb (e l)),
178:       (∀ b, c'.comb b = c.comb (∑ k, b k • e k)) ∧ ∀ k, c'.comb (Pi.single k 1) = c.comb (e k) := by
179:   refine ⟨⟨fun b => c.comb (∑ k, b k • e k), fun a b => ?_, fun t a => ?_, fun a b => ?_⟩, fun _ => rfl, fun k => ?_⟩
180:   · simp only [← c.w952185, Pi.add_apply, add_smul, Finset.sum_add_distrib]
181:   · simp only [← c.w872667, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
182:   · rw [c.w207127]
183:     refine Finset.sum_congr rfl fun k _ => ?_
184:     rw [w593988.w044525, c.w207127, Finset.mul_sum]
185:     refine Finset.sum_congr rfl fun l _ => ?_
186:     rw [w593988.w044525]
187:     ring
188:   · simp [Pi.single_apply]
189: end w420173
190: 
191: end w357961.w075803

---

## Assistant

_Thinking:_

Analyzing Lean code definitions for w560912 L and w080701 to identify L² space and uniform distribution structures.

**Tool: read**

**Input:**
```json
{
  "path": "Arithmetic/project-01/src/P/M71103.lean",
  "limit": 120
}
```

Read file Arithmetic/project-01/src/P/M71103.lean, lines 1-120
1: module
2: 
3: public import P.M81603
4: public import P.M99878
5: 
6: @[expose] public section
7: 
8: open Filter Topology MeasureTheory Set
9: open scoped NNReal ENNReal BigOperators
10: noncomputable section
11: namespace w357961
12: 
13: namespace w560912
14: open w903466
15: variable {L : Type*} [w694147 L]
16: 
17: theorem w773476 (x y : w560912 L) (c : ℝ) :
18:     w663959 (x.v933416 c) y = (w663959 x y).map fun p => (p.1 + c, p.2) :=
19:   w562734 _ _ fun a b => by
20:     rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), w328518, ← w076839]
21:     congr 1
22:     ext p
23:     simp [Prod.le_def]
24: 
25: private theorem w873038 (a : ℝ) {f g : ℝ × ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
26:     Measurable fun p : ℝ × ℝ => if a ≤ p.1 then f p else g p :=
27:   Measurable.ite (measurableSet_le measurable_const measurable_fst) hf hg
28: 
29: theorem w648317 (x y : w560912 L) (a : ℝ) :
30:     w663959 (v777704 (x.step a)) y = (w663959 x y).map fun p => (if a ≤ p.1 then 1 else 0, p.2) :=
31:   w562734 _ _ fun c b => by
32:     rw [map_measureReal_apply ((w873038 a measurable_const measurable_const).prodMk measurable_snd)
33:       (measurableSet_Ici.prod measurableSet_Ici)]
34:     rcases le_or_gt c 0 with h₀ | h₀
35:     · rw [w810909 _ h₀, top_inf_eq, ← w509481 x y]
36:       congr 1
37:       ext p
38:       by_cases h : a ≤ p.1 <;> simp [h, h₀, h₀.trans zero_le_one]
39:     rcases le_or_gt c 1 with h₁ | h₁
40:     · rw [w429276 _ h₀ h₁, ← w076839]
41:       congr 1
42:       ext p
43:       by_cases h : a ≤ p.1 <;> simp [h, h₀.not_ge, h₁, Prod.le_def]
44:     · rw [w768250 _ h₁, bot_inf_eq, w694147.val_bot, ← measureReal_empty (μ := w663959 x y)]
45:       congr 1
46:       ext p
47:       by_cases h : a ≤ p.1 <;> simp [h, h₀.not_ge, h₁.not_ge]
48: 
49: theorem w858248 (x y : w560912 L) : x.v463997 = ∫ p, p.1 ∂w663959 x y := by
50:   rw [v463997, ← w687610 x y, integral_map measurable_fst.aemeasurable (by fun_prop)]
51: 
52: theorem w734201 (x y : w560912 L) : y.v463997 = ∫ p, p.2 ∂w663959 x y := by
53:   rw [v463997, ← w362420 x y, integral_map measurable_snd.aemeasurable (by fun_prop)]
54: 
55: theorem w811940 (x y : w560912 L) : Integrable (fun p : ℝ × ℝ => p.1) (w663959 x y) :=
56:   (w317781 x y).integrable one_le_two
57: theorem w495244 (x y : w560912 L) : Integrable (fun p : ℝ × ℝ => p.2) (w663959 x y) :=
58:   (w039952 x y).integrable one_le_two
59: theorem w074202 (x y : w560912 L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (w663959 x y) :=
60:   (w317781 x y).integrable_mul (w039952 x y)
61: 
62: theorem w129695 (x y : w560912 L) (c : ℝ) : w530770 (x.v933416 c) y = w530770 x y + c * y.v463997 := by
63:   rw [w360990, w360990, w773476, integral_map (by fun_prop) (by fun_prop), w734201 x y, ← integral_const_mul,
64:     ← integral_add (w074202 x y) ((w495244 x y).const_mul c)]
65:   simp only [add_mul]
66: 
67: theorem w744319 (x y : w560912 L) (c : ℝ) : w530770 x (y.v933416 c) = w530770 x y + c * x.v463997 := by
68:   rw [w044525, w129695, w044525]
69: 
70: theorem w787464 (c : ℝ) : (0 : w560912 L).v933416 c = const c := by
71:   ext a; simp [w767154, w683294]
72: 
73: theorem w120078 (c : ℝ) (y : w560912 L) : w530770 (const c) y = c * y.v463997 := by
74:   rw [← w787464, w129695, w468558, zero_add]
75: 
76: theorem w669734 (x : w560912 L) (c : ℝ) : (x.v933416 c).v463997 = x.v463997 + c * v296260 L := by
77:   rw [w858248 _ x, w773476, integral_map (by fun_prop) (by fun_prop), w858248 x x,
78:     integral_add (w811940 x x) (integrable_const c), integral_const, w650176, smul_eq_mul, mul_comm]
79: 
80: theorem w745794 : (0 : w560912 L).v463997 = 0 := by
81:   simpa [w087532] using (w120078 (L := L) 1 0).symm
82: 
83: theorem w727818 (c : ℝ) : (const c : w560912 L).v463997 = c * v296260 L := by
84:   rw [← w787464, w669734, w745794, zero_add]
85: 
86: theorem w064075 (t : ℝ≥0) (x : w560912 L) : (t • x).v463997 = t * x.v463997 := by
87:   simpa [w120078] using w659468 t (const 1) x
88: 
89: theorem w315221 (x y : w560912 L) (a : ℝ) : w530770 (v777704 (x.step a)) y = ∫ p, (if a ≤ p.1 then p.2 else 0) ∂w663959 x y := by
90:   rw [w360990, w648317, integral_map
91:     ((w873038 a measurable_const measurable_const).prodMk measurable_snd).aemeasurable (by fun_prop)]
92:   simp only [ite_mul, one_mul, zero_mul]
93: 
94: theorem w470132 (S : L) : (v777704 S).step 1 = S := w429276 S one_pos le_rfl
95: 
96: theorem w011712 (x y : w560912 L) (a b : ℝ) :
97:     w530770 (v777704 (x.step a)) (v777704 (y.step b)) = val (x.step a ⊓ y.step b) := by
98:   have hm : Measurable fun p : ℝ × ℝ => (p.2, if a ≤ p.1 then (1 : ℝ) else 0) :=
99:     measurable_snd.prodMk (w873038 a measurable_const measurable_const)
100:   have law : w663959 y (v777704 (x.step a)) = (w663959 x y).map fun p => (p.2, if a ≤ p.1 then 1 else 0) := by
101:     rw [w240448, w648317, Measure.map_map measurable_swap
102:       ((w873038 a measurable_const measurable_const).prodMk measurable_snd)]
103:     rfl
104:   rw [w044525, w315221, law, integral_map hm.aemeasurable
105:     (w873038 b measurable_snd measurable_const).aestronglyMeasurable, ← w076839,
106:     ← integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici)]
107:   congr 1
108:   ext p
109:   by_cases h : a ≤ p.1 <;> by_cases h' : b ≤ p.2 <;> simp [indicator, h, h', Prod.le_def]
110: 
111: theorem w229852 (S T : L) : w530770 (v777704 S) (v777704 T) = val (S ⊓ T) := by
112:   simpa only [w470132] using w011712 (v777704 S) (v777704 T) 1 1
113: 
114: theorem w226703 : v777704 (⊤ : L) = const 1 := by
115:   ext a; simp only [w340612, w683294]; split_ifs with h h' <;> first | rfl | linarith
116: 
117: theorem w390320 : v777704 (⊥ : L) = 0 := by
118:   ext a; simp only [w340612, w767154, ite_self]
119: 
120: theorem w489059 (S : L) : (v777704 S).v463997 = val S := by
[Output truncated. Continue reading with offset: 121]

**Tool: read**

**Input:**
```json
{
  "path": "Arithmetic/project-01/src/P/M10674.lean",
  "limit": 140
}
```

Read file Arithmetic/project-01/src/P/M10674.lean, lines 1-104
1: module
2: 
3: public import P.M70436
4: public import P.M29940
5: import P.M07101
6: 
7: @[expose] public section
8: 
9: open Filter Topology MeasureTheory
10: open scoped NNReal ENNReal BigOperators
11: noncomputable section
12: namespace w357961
13: universe u
14: 
15: namespace w903466
16: variable {X : Type*} [MetricSpace X] [w903466 X] [v767560 X]
17: section Metric
18: omit [v767560 X]
19: theorem v039638 (a : ℝ≥0) (x y : X) : dist (a • x) (a • y) = a * dist x y := w889043 a x y
20: @[simp] theorem v720974 (x : X) : (0 : ℝ≥0) • x = 0 := zero_smul' x
21: @[simp] theorem v171606 (a : ℝ≥0) : a • (0 : X) = 0 := by
22:   rw [← v720974 (0 : X), ← mul_smul, mul_zero]
23: theorem w603083 (x : X) : 0 ≤ w225675 x := dist_nonneg
24: @[simp] theorem w986523 : w225675 (0 : X) = 0 := dist_self _
25: theorem w196176 {x : X} : w225675 x = 0 ↔ x = 0 := dist_eq_zero
26: theorem w889675 (a : ℝ≥0) (x : X) : w225675 (a • x) = a * w225675 x := by
27:   rw [w225675, w225675, ← v039638, v171606]
28: theorem w044525 (x y : X) : w530770 x y = w530770 y x := by rw [w530770, w530770, dist_comm, add_comm]
29: theorem w206583 (x : X) : w530770 x x = w225675 x ^ 2 := by simp [w530770]
30: @[simp] theorem w087532 (x : X) : w530770 x 0 = 0 := by simp [w530770, w225675]
31: @[simp] theorem w468558 (x : X) : w530770 0 x = 0 := by rw [w044525, w087532]
32: theorem v758105 (x y : X) : dist x y ^ 2 = w225675 x ^ 2 + w225675 y ^ 2 - 2 * w530770 x y := by rw [w530770]; ring
33: theorem w248048 (x y : X) : |w530770 x y| ≤ w225675 x * w225675 y := by
34:   have h₁ : dist x y ≤ w225675 x + w225675 y := dist_triangle_right x y 0
35:   have h₂ : |w225675 x - w225675 y| ≤ dist x y := abs_dist_sub_le x y 0
36:   have h₃ := sq_le_sq' (by linarith [dist_nonneg (x := x) (y := y), w603083 x, w603083 y]) h₁
37:   have h₄ := sq_le_sq' (by linarith [dist_nonneg (x := x) (y := y), abs_nonneg (w225675 x - w225675 y)]) h₂
38:   rw [sq_abs] at h₄
39:   rw [w530770, abs_le]
40:   constructor <;> nlinarith
41: theorem w491093 : Continuous fun p : X × X => w530770 p.1 p.2 := by unfold w530770 w225675; fun_prop
42: theorem v984805 : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := w539883.v984805
43: theorem w723331 {Y : Type*} [MetricSpace Y] [w903466 Y] {f : X → Y} (hf : Isometry f) (h0 : f 0 = 0) (x y : X) :
44:     w530770 (f x) (f y) = w530770 x y := by simp only [w530770, w225675, ← h0, hf.dist_eq]
45: end Metric
46: theorem w335579 (a b : ℝ≥0) (x y : X) : w530770 (a • x) (b • y) = a * b * w530770 x y := w539883.w335579 a b x y
47: theorem w828581 (z x y : X) : w530770 z x + w530770 z y ≤ w530770 z (x ⊞₂ y) := w539883.w828581 z x y
48: theorem w909958 (x y : X) : w225675 (x ⊞₂ y) ^ 2 = w225675 x ^ 2 + w225675 y ^ 2 + 2 * w530770 x y := w539883.w909958 x y
49: theorem w933315 (x y x' y' : X) : dist (x ⊞₂ y) (x' ⊞₂ y') ≤ dist x x' + dist y y' := w539883.w933315 x y x' y'
50: theorem w809199 (x y : X) : dist x (x ⊞₂ y) = w225675 y := w539883.w809199 x y
51: theorem w097848 (x x' y y' : X) : w530770 x y - w530770 x' y - w530770 x y' + w530770 x' y' ≤ dist x x' * dist y y' := w539883.w097848 x x' y y'
52: theorem w062227.v084743 {K : Set X} (h : w062227 K) {x y z : X} (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) :
53:     x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := w539883.w832142 h hx hy hz
54: theorem w661912 (x y : X) : x ⊞₂ y = y ⊞₂ x := by rw [box, box, v767560.w039291]
55: @[simp] theorem w360789 (x : X) : x ⊞₂ 0 = x := w539883.w360789 x
56: @[simp] theorem w305512 (x : X) : 0 ⊞₂ x = x := by rw [w661912, w360789]
57: theorem w658576 (a : ℝ≥0) (x y : X) : a • (x ⊞₂ y) = a • x ⊞₂ a • y := w539883.w658576 a x y
58: theorem w224828 (a b : ℝ≥0) (x : X) : a • x ⊞₂ b • x = (a + b) • x := w539883.w224828 a b x
59: theorem w773943 (a : ℝ≥0) (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
60:     a • v767560.w281695 x y t = v767560.w281695 (a • x) (a • y) t := w539883.w773943 a x y ht
61: theorem w918220 (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
62:     v767560.w281695 x y t = (1 - t).toNNReal • x ⊞₂ t.toNNReal • y := w539883.w918220 x y ht
63: theorem w275544 (x y : X) : v767560.mid x y = (1 / 2 : ℝ≥0) • (x ⊞₂ y) := by
64:   rw [box, ← mul_smul]; norm_num
65: theorem w000746 (x y y' : X) : w530770 x y - w530770 x y' ≤ w225675 x * dist y y' := by
66:   have := w097848 x 0 y y'
67:   rwa [w468558, w468558, sub_zero, add_zero] at this
68: theorem w366186 (x y y' : X) : |w530770 x y - w530770 x y'| ≤ w225675 x * dist y y' :=
69:   abs_sub_le_iff.2 ⟨w000746 x y y', dist_comm y y' ▸ w000746 x y' y⟩
70: theorem w126598 (a : ℝ≥0) (x y : X) : w530770 (a • x) y = a * w530770 x y := by
71:   simpa using w335579 a 1 x y
72: theorem w659468 (a : ℝ≥0) (x y : X) : w530770 x (a • y) = a * w530770 x y := by
73:   simpa using w335579 1 a x y
74: theorem w135531 (z : X) : v767560.w496661 (w530770 z) := w539883.w135531 z
75: theorem w327532 : Continuous fun p : X × X => p.1 ⊞₂ p.2 := w539883.w327532
76: theorem w966426 {w x y : X} (h : w225675 w ≤ w225675 (x ⊞₂ y)) (h' : w225675 (x ⊞₂ y) ^ 2 ≤ w530770 w x + w530770 w y) :
77:     w = x ⊞₂ y := w539883.w966426 h h'
78: theorem w191633 {Y : Type*} [MetricSpace Y] [w903466 Y] [v767560 Y] {f : X → Y} (hf : LipschitzWith 1 f)
79:     (hs : ∀ (a : ℝ≥0) x, f (a • x) = a • f x) {x y : X} (h : dist (f x) (f y) = dist x y) :
80:     f (x ⊞₂ y) = f x ⊞₂ f y := by
81:   rw [box, hs, v767560.mid, v767560.w649846 hf h (by norm_num)]; rfl
82: theorem w051577 {K : Set X} (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (hb : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K) :
83:     v767560.w258758 K := fun x hx y hy t ht => by
84:   rw [w918220 x y ht]; exact hb _ (hs _ _ hx) _ (hs _ _ hy)
85: theorem w701848 {K : Set X} (h : v767560.w258758 K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) {x y : X}
86:     (hx : x ∈ K) (hy : y ∈ K) : x ⊞₂ y ∈ K := hs _ _ (h x hx y hy _ (by norm_num))
87: theorem w303733 {K : Set X} (h : v767560.w248633 K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
88:     w530770 z (v767560.proj K z) = w225675 (v767560.proj K z) ^ 2 ∧ ∀ u ∈ K, w530770 z u ≤ w530770 (v767560.proj K z) u :=
89:   w539883.w303733 h hs z
90: theorem w142297 [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
91:     (h1 : ∑ i ∈ s, w i = 1) : (∀ u, ∑ i ∈ s, w i * w530770 (x i) u ≤ w530770 (v767560.w831868 s w x) u) ∧
92:       ∑ i ∈ s, w i * w530770 (x i) (v767560.w831868 s w x) = w225675 (v767560.w831868 s w x) ^ 2 := w539883.w142297 s w x h0 h1
93: theorem w629692 (x : ℕ → X) (n : ℕ) : v767560.w901257 x n = ((n : ℝ≥0) + 1)⁻¹ • w502595 x (n + 1) :=
94:   w539883.w629692 x n
95: theorem w172238 (z : X) (x : ℕ → X) (n : ℕ) : ∑ i ∈ Finset.range n, w530770 z (x i) ≤ w530770 z (w502595 x n) :=
96:   w539883.w172238 z x n
97: theorem w627611 (V x y : X) : Antitone fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
98:   w539883.w627611 V x y
99: theorem w520121 (x : X) : v767560.w375085 (fun t : ℝ≥0 => t • x) (w225675 x) := fun s t => by
100:   rw [w373261, mul_comm]; rfl
101: theorem w853980 (x n : X) : v767560.w427330 (fun t : ℝ≥0 => t • x) n = w530770 x n := w539883.w853980 x n
102: end w903466
103: 
104: end w357961

**Tool: read**

**Input:**
```json
{
  "path": "Arithmetic/project-01/src/P/M28137.lean",
  "limit": 140
}
```

Read file Arithmetic/project-01/src/P/M28137.lean, lines 1-140
1: module
2: public import P.M44118
3: public import Q.M54411
4: 
5: @[expose] public section
6: 
7: noncomputable section
8: namespace w357961.w560388.w846893
9: open MvPolynomial
10: 
11: variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}
12: 
13: private theorem v544855 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
14: 
15: omit [Fact p.Prime] in
16: private theorem w221478 (ω : ι → ℝ) (v : v973332 dep) (k : ℕ) :
17:     v957260 p ω (Finsupp.single v k) = k * (ω v.1.1 * w269440 p v) := by
18:   rw [v957260, Finsupp.weight_single, nsmul_eq_mul]
19: 
20: omit [Fact p.Prime] in
21: private theorem w097386 (ω : ι → ℝ) : v957260 p ω (0 : v174850 dep) = 0 := map_zero _
22: 
23: omit [Fact p.Prime] in
24: private theorem w975539 (ω : ι → ℝ) (a : v174850 dep) :
25:     v957260 p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * w269440 p v) := by
26:   simp only [v957260, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
27: 
28: omit [Fact p.Prime] in
29: private theorem w406083 (ω₁ ω₂ : ι → ℝ) (a : v174850 dep) :
30:     v957260 p (fun l => ω₁ l + ω₂ l) a = v957260 p ω₁ a + v957260 p ω₂ a := by
31:   simp only [w975539, ← Finset.sum_add_distrib]
32:   exact Finset.sum_congr rfl fun v _ => by ring
33: 
34: omit [Fact p.Prime] in
35: private theorem w279171 [DecidableEq ι] (l : ι) : w731930 p (0 : v174850 dep) l = 0 := map_zero _
36: 
37: omit [Fact p.Prime] in
38: private theorem w466836 [DecidableEq ι] (a b : v174850 dep) (l : ι) : w731930 p (a + b) l = w731930 p a l + w731930 p b l :=
39:   map_add _ _ _
40: 
41: omit [Fact p.Prime] in
42: private theorem w122871 [DecidableEq ι] (v : v973332 dep) (k : ℕ) (l : ι) :
43:     w731930 p (Finsupp.single v k) l = if v.1.1 = l then k * p ^ v.1.2 else 0 := by
44:   rw [w731930, Finsupp.weight_single, smul_eq_mul, mul_ite, mul_zero]
45: 
46: theorem w267481 (v : v973332 dep) : 0 < w269440 p v := by
47:   exact div_pos (pow_pos v544855 _) (pow_pos v544855 _)
48: theorem w300495 (v : v973332 dep) : w269440 p v ≤ 1 := by
49:   rw [w269440, div_le_one (pow_pos v544855 _)]
50:   exact pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).one_le) v.2
51: theorem w763942 (ω : ι → ℝ) (a b : v174850 dep) : v957260 p ω (a + b) = v957260 p ω a + v957260 p ω b := map_add _ _ _
52: theorem w073840 {ω : ι → ℝ} (h : ∀ l, 0 ≤ ω l) (a : v174850 dep) : 0 ≤ v957260 p ω a := by
53:   rw [w975539]
54:   exact Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (h _) (w267481 v).le)
55: theorem w946431 {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) (a : v174850 dep) : v957260 p ω a ≤ v957260 p ω' a := by
56:   rw [w975539, w975539]
57:   exact Finset.sum_le_sum fun v _ =>
58:     mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h _) (w267481 v).le) (Nat.cast_nonneg _)
59: theorem w723958 [Fintype ι] [DecidableEq ι] (ω : ι → ℝ) (a : v174850 dep) :
60:     v957260 p ω a = ∑ l, ω l * ((w731930 p a l : ℝ) * p / (p : ℝ) ^ dep l) := by
61:   induction a using Finsupp.induction_linear with
62:   | zero => simp [w097386, w279171]
63:   | add a b ha hb =>
64:     rw [w763942, ha, hb, ← Finset.sum_add_distrib]
65:     refine Finset.sum_congr rfl fun l _ => ?_
66:     rw [w466836]; push_cast; ring
67:   | single v k =>
68:     rw [w221478, Finset.sum_eq_single v.1.1]
69:     · rw [w122871, ite_eq_left rfl, w269440]; push_cast; ring
70:     · intro l _ hl
71:       rw [w122871, ite_eq_right hl.symm]; simp
72:     · simp
73: theorem w563870 [Finite ι] (γ : ℝ) : {a : v174850 dep | v957260 p 1 a ≤ γ}.Finite := by
74:   classical
75:   let b : v174850 dep := Finsupp.equivFunOnFinite.symm fun v => ⌈γ / w269440 p v⌉₊
76:   refine (Set.finite_Iic b).subset fun a ha v => ?_
77:   have hsplit : v957260 p 1 a = v957260 p 1 (a.erase v) + v957260 p 1 (Finsupp.single v (a v)) := by
78:     rw [← w763942, Finsupp.erase_add_single]
79:   have w220781 : 0 ≤ v957260 p 1 (a.erase v) := w073840 (fun _ => zero_le_one) _
80:   have w573381 : (a v : ℝ) * w269440 p v ≤ γ := by
81:     have ha' : v957260 p 1 a ≤ γ := ha
82:     rw [hsplit, w221478, Pi.one_apply, one_mul] at ha'
83:     linarith
84:   have hceil : (a v : ℝ) ≤ (⌈γ / w269440 p v⌉₊ : ℕ) := ((le_div_iff₀ (w267481 v)).2 w573381).trans (Nat.le_ceil _)
85:   exact_mod_cast hceil
86: 
87: section ring
88: variable {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ} {Q R : v129527 K dep}
89: 
90: theorem w606670 : Q ∈ w271546 p dep K ω γ ↔ ∀ a ∈ Q.support, v957260 p ω a ≤ γ := Iff.rfl
91: theorem w516864 : Q ∈ w240864 p dep K ω γ ↔ ∀ a ∈ Q.support, v957260 p ω a < γ := Iff.rfl
92: theorem w910113 : Q ∈ w360719 p dep K ω γ ↔ ∀ a ∈ Q.support, γ ≤ v957260 p ω a := Iff.rfl
93: theorem w230301 : Q ∈ w518310 p dep K ω γ ↔ ∀ a ∈ Q.support, γ < v957260 p ω a := Iff.rfl
94: theorem w423200 : Q ∈ w548977 p dep K ω γ ↔ ∀ a ∈ Q.support, v957260 p ω a = γ := Iff.rfl
95: 
96: theorem w367133 {a : v174850 dep} (ha : a ∈ (Q * R).support) :
97:     ∃ b ∈ Q.support, ∃ c ∈ R.support, a = b + c := by
98:   classical
99:   obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul Q R ha)
100:   exact ⟨b, hb, c, hc, rfl⟩
101: theorem w294710 (h : Q ∈ w271546 p dep K ω γ) (h' : R ∈ w271546 p dep K ω γ') : Q * R ∈ w271546 p dep K ω (γ + γ') := by
102:   intro a ha
103:   obtain ⟨b, hb, c, hc, rfl⟩ := w367133 ha
104:   exact (w763942 ω b c).trans_le (add_le_add (w606670.1 h b hb) (w606670.1 h' c hc))
105: theorem w888703 (h : Q ∈ w271546 p dep K ω γ) (h' : R ∈ w240864 p dep K ω γ') : Q * R ∈ w240864 p dep K ω (γ + γ') := by
106:   intro a ha
107:   obtain ⟨b, hb, c, hc, rfl⟩ := w367133 ha
108:   exact (w763942 ω b c).trans_lt (add_lt_add_of_le_of_lt (w606670.1 h b hb) (w516864.1 h' c hc))
109: theorem w262550 (h : Q ∈ w360719 p dep K ω γ) (h' : R ∈ w360719 p dep K ω γ') : Q * R ∈ w360719 p dep K ω (γ + γ') := by
110:   intro a ha
111:   obtain ⟨b, hb, c, hc, rfl⟩ := w367133 ha
112:   exact (add_le_add (w910113.1 h b hb) (w910113.1 h' c hc)).trans_eq (w763942 ω b c).symm
113: theorem w545178 (h : Q ∈ w518310 p dep K ω γ) (h' : R ∈ w360719 p dep K ω γ') : Q * R ∈ w518310 p dep K ω (γ + γ') := by
114:   intro a ha
115:   obtain ⟨b, hb, c, hc, rfl⟩ := w367133 ha
116:   exact (add_lt_add_of_lt_of_le (w230301.1 h b hb) (w910113.1 h' c hc)).trans_eq (w763942 ω b c).symm
117: theorem w256183 (h : Q ∈ w548977 p dep K ω γ) (h' : R ∈ w548977 p dep K ω γ') : Q * R ∈ w548977 p dep K ω (γ + γ') := by
118:   intro a ha
119:   obtain ⟨b, hb, c, hc, rfl⟩ := w367133 ha
120:   exact (w763942 ω b c).trans (congrArg₂ (· + ·) (w423200.1 h b hb) (w423200.1 h' c hc))
121: 
122: omit [Fact p.Prime] in
123: private theorem w094232 {a : v174850 dep} (ha : a ∈ (1 : v129527 K dep).support) : v957260 p ω a = 0 := by
124:   rw [← C_1] at ha
125:   rw [w548559.w204929.w431434 ha, w097386]
126: 
127: theorem w539713 (h : Q ∈ w271546 p dep K ω γ) (k : ℕ) : Q ^ k ∈ w271546 p dep K ω (k * γ) := by
128:   induction k with
129:   | zero =>
130:     rw [pow_zero, Nat.cast_zero, zero_mul]
131:     exact w606670.2 fun a ha => (w094232 ha).le
132:   | succ k ih =>
133:     rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
134:     exact w294710 ih h
135: theorem w034142 (h : Q ∈ w360719 p dep K ω γ) (k : ℕ) : Q ^ k ∈ w360719 p dep K ω (k * γ) := by
136:   induction k with
137:   | zero =>
138:     rw [pow_zero, Nat.cast_zero, zero_mul]
139:     exact w910113.2 fun a ha => (w094232 ha).ge
140:   | succ k ih =>
[Output truncated. Continue reading with offset: 141]

---

## Assistant

_Thinking:_

Analyzing a lattice-based probability space and coupling measure for expectation and inner product definitions.

_Thinking:_

Identifying a namespace collision between L² type and filtration leaf and noting Witt-vector weighted degree definitions.

w560388 is a real-weighted Witt filtration generalizing Q's Witt cluster; w560912 is an L² space over a measured lattice. Sampling the remaining big clusters and the w387988 root files next.

**Tool: shell**

**Input:**
```json
{
  "command": "python3 - << 'PY'\nimport sqlite3\ncon=sqlite3.connect('index/repo.sqlite'); con.row_factory=sqlite3.Row\ndef show(q,args=(),n=25):\n    for r in con.execute(q,args):\n        d=dict(r); print(d.get('full_name'), d.get('kind'), d.get('defined_in_module'), d.get('line_no'), \"::\", (d.get('signature') or '')[:260])\n    print()\nprint(\"== decls named w560912/w322504/w961244 under w357961 (type defs) ==\")\nshow(\"SELECT full_name,kind,defined_in_module,line_no,signature FROM declarations WHERE base_name IN ('w560912','w322504','w961244','v747052') AND (enclosing_namespace='w357961' OR enclosing_namespace LIKE 'w357961.%') AND defined_in_sha256 IN (SELECT canonical_sha FROM modules m WHERE m.module=declarations.defined_in_module) ORDER BY full_name LIMIT 30\")\nprint(\"== root-level w357961 type-like decls (class/structure/inductive/abbrev/def, canonical) ==\")\nshow(\"SELECT full_name,kind,defined_in_module,line_no,signature FROM declarations WHERE enclosing_namespace='w357961' AND kind IN ('class','structure','inductive','abbrev','def') AND defined_in_sha256 IN (SELECT canonical_sha FROM modules m WHERE m.module=declarations.defined_in_module) ORDER BY kind, full_name\", n=80)\nPY"
}
```

== decls named w560912/w322504/w961244 under w357961 (type defs) ==
w357961.v747052 structure P.M52415 13 :: structure v747052 (R : Type) [CommRing R] : Type (max 1 (u + 1)) where W : Type u [w517436 : AddCommGroup W] [mod : Module R W] D : ∀ ι : Type, Set (Submodule R (ι → W)) bot_mem : ∀ ι [Fintype ι], ⊥ ∈ D ι inf_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → 
w357961.v810778.v335278.v747052 def P.M12343 17 :: def v747052 (P : (ι → F) → Prop) (s : ℕ) (q : (ι → F) → Prop) : Prop
w357961.w322504 structure P.M03434 31 :: structure w322504 (R : Type) [CommRing R] extends w961244.{u} R where fin : rel (⊤ : tov747052.Sub Unit) ⊥ ≠ ∞
w357961.w560912 structure P.M81685 13 :: @[ext] structure w560912 (L : Type*) [w694147 L] where step : ℝ → L anti : Antitone step left : ∀ a, step a = ⨅ b ∈ Set.Iio a, step b top : ⨆ a, step a = ⊤ bot : ⨅ a, step a = ⊥ w143785 : IntegrableOn (fun a => a * val (step a)) (Set.Ioi 0) w394606 : Integrabl
w357961.w961244 structure P.M03434 27 :: structure w961244 (R : Type) [CommRing R] extends w924590.{u} R where strict : ∀ {ι} [Fintype ι] {A B : tov747052.Sub ι}, rel A B = 0 → A ≤ B complete : tow924590.v875870

== root-level w357961 type-like decls (class/structure/inductive/abbrev/def, canonical) ==
w357961.v257026 abbrev P.M64137 27 :: abbrev v257026 : Type
w357961.v297605 abbrev P.M82827 13 :: abbrev v297605
w357961.v973332 abbrev P.M64137 29 :: abbrev v973332 : Type
w357961.w142571 abbrev P.M64137 57 :: abbrev w142571 (N : Type) [w855532 N] : Type
w357961.w156992 abbrev P.M64375 99 :: abbrev w156992 {P : Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ) (y : V → P) : w048932 P
w357961.w473935 abbrev P.M64137 136 :: abbrev w473935 (N : Type) [w855532 N] : Type 1
w357961.w547644 abbrev P.M19020 19 :: abbrev w547644 (X : Type) [MulAction (w354531 v642603) X] (Z : v973332 v642603) : Set X
w357961.w637941 abbrev P.M32461 18 :: abbrev w637941 (P : Nat.Primes) : Type
w357961.w758492 abbrev P.M08261 44 :: abbrev w758492 {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)] (o : ∀ i, X i) (s : I → ℝ)
w357961.w837720 abbrev P.M90956 18 :: abbrev w837720 (R : Type) [CommRing R] {ι κ : Type} (t : Matrix κ ι ℤ) : Matrix κ ι R
w357961.w873584 abbrev P.M82827 32 :: abbrev w873584 : Prop
w357961.w962155 abbrev P.M35571 100 :: abbrev w962155 (en : E → Bool → V) (S : (∀ v, X v) → ℚ) (n : E → ℕ) : Prop
w357961.v767560 class P.M44698 13 :: class v767560 (X : Type*) [MetricSpace X] : Prop extends CompleteSpace X where w323410 : ∀ x y : X, ∃ m : X, ∀ z, dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4
w357961.w058570.IsDense class P.M79179 13 :: class w058570.IsDense {K : Type} [Field K] (W : w058570 K) : Prop where dense : ∀ (ι : Type) [Fintype ι], W.M.w056596 W.v160903 ι = Set.univ w641148 : ∃ α : K, α ≠ 0 ∧ α ≠ 1
w357961.w529494 class P.M01175 33 :: class w529494 (L : Type*) [Lattice L] extends w919496 L where rank : ℝ shift : ℝ → L ≃o L shift_add : ∀ s t a, shift (s + t) a = shift s (shift t a) w439090 : ∀ s a, val (shift s a) = val a + s * rank base : L w823633 : val base = 0 w944690 : ∀ s, 0 ≤ s → base
w357961.w694147 class P.M01175 29 :: class w694147 (L : Type*) extends CompleteLattice L, w919496 L where val_bot : val (⊥ : L) = 0
w357961.w855532 class P.M64137 13 :: class w855532 (N : Type) where size : N → ℕ two_le : ∀ n, 2 ≤ size n
w357961.w903466 class P.M70436 13 :: class w903466 (X : Type*) [MetricSpace X] extends Zero X, MulAction ℝ≥0 X where zero_smul' : ∀ x : X, (0 : ℝ≥0) • x = 0 w889043 : ∀ (a : ℝ≥0) (x y : X), dist (a • x) (a • y) = a * dist x y w373261 : ∀ (a b : ℝ≥0) (x : X), dist (a • x) (b • x) = |(a:ℝ) - b| * d
w357961.w919496 class P.M01175 13 :: class w919496 (L : Type*) [Lattice L] where val : L → ℝ w391512 : ∀ a b, val (a ⊔ b) + val (a ⊓ b) = val a + val b strict : StrictMono val up : ∀ a : ℕ → L, Monotone a → BddAbove (Set.range fun n => val (a n)) → ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => val (a n
w357961.Flat.w684939 def P.M82827 34 :: def Flat.w684939 (F : Flat) (x : w048932 v297605) (S : Finset ℕ) (s H c : ℝ) : Prop
w357961.Integral def P.M64375 38 :: def Integral (T : (∀ v, X v) → ℚ) : Prop
w357961.Renaming def P.M64137 41 :: def Renaming (g : Equiv.Perm (v257026 N)) (I : Finset N) : Prop
w357961.ht def P.M69642 20 :: def ht (p : ℤ × ℤ) : ℝ
w357961.push def P.M64375 31 :: def push (h : V → V') (T : (∀ v, X v) → ℚ) (z : V' → ∀ v, X v) : ℚ
w357961.v036057 def P.M55032 11 :: private def v036057 (s b : ℝ) : ℝ
w357961.v089970 def P.M64373 13 :: def v089970 {R : Type} [CommRing R] (W : Type u) [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype ι] (t : Matrix κ ι R) : (ι → W) →ₗ[R] (κ → W) where toFun x k
w357961.v187697 def P.M64137 37 :: def v187697 (I : Finset N) : v973332 N
w357961.v219170 def P.M72448 18 :: private def v219170 (z : ℤ) (k : ℕ) : SignType
w357961.v232916 def P.M33392 13 :: def v232916 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) : ℕ
w357961.v296260 def P.M01175 31 :: def v296260 (L : Type*) [w694147 L] : ℝ
w357961.v354363.w412887 def P.M48067 171 :: def v354363.w412887 (hQ : w518198 Q) (h : w887255 Q J Δ) (hf : v354363 Q J f) : w791443 (w757818 Q) where o
w357961.v385319 def P.M69642 21 :: def v385319 (p : ℤ × ℤ) : ℚ × ℚ
w357961.v386819 def P.M27731 20 :: noncomputable def v386819 (E : Finset (Λ × Λ)) (len : Λ × Λ → ℝ) (ρ : ℝ) : (Λ → Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊) → ℚ
w357961.v412880.w407020 def P.M59938 18 :: def v412880.w407020 {P : Type} (F : v412880 P) (x : (∀ v, X v) → ℚ) (y : Λ → P) (s H c : ℝ) : Prop
w357961.v412880.w623087 def P.M80111 14 :: def v412880.w623087 (F : v412880 P) (x : (∀ v, X v) → ℚ) (y : V → P) (θ δ h s : ℝ) : Prop
w357961.v642603 def P.M64137 21 :: def v642603 : Type
w357961.v642603.approx def P.M52896 41 :: def v642603.approx (k : ℕ) (ω : v257026 w656522) : v257026 v642603
w357961.v642603.v046045 def P.M52896 14 :: def v642603.v046045 (n : v642603) (j : ℕ) : w656522
w357961.v642603.v163401 def P.M85227 119 :: def v642603.v163401 (c : ℕ) (ω : v257026 v642603) : v257026 v642603
w357961.v642603.v436608 def P.M52896 15 :: def v642603.v436608 (k : ℕ) (ω : v257026 w656522) (n : v642603) : ℕ
w357961.v642603.v602423 def P.M85227 115 :: def v642603.v602423 (c : ℕ) (n : v642603) : v642603
w357961.v642603.v923614 def P.M52896 42 :: def v642603.v923614 (k : ℕ) (I : Finset v642603) : Finset w656522
w357961.v642603.w546186 def P.M85227 120 :: def v642603.w546186 (c : ℕ) : v973332 v642603
w357961.v747052.Sub.w668941 def P.M17294 15 :: def v747052.Sub.w668941 {R : Type} [CommRing R] {M : v747052.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ) : M.Sub (ι × κ)
w357961.v747052.v376620 def P.M52415 99 :: @[reducible] def v747052.v376620 {R : Type} [CommRing R] (W : Type u) [AddCommGroup W] [Module R W] (D : ∀ ι : Type, Set (Submodule R (ι → W))) (h : w520108 R W D) : v747052.{u} R where W
w357961.v827334.w879574 def P.M24562 34 :: def v827334.w879574 (m : v827334) : w915910 w656522
w357961.v949032 def P.M64375 17 :: def v949032 [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop
w357961.v973109 def P.M64137 48 :: def v973109 (I : Finset N) (a : (n : I) → Fin (w855532.size (n : N))) : v257026 N
w357961.v973332.move def P.M64137 46 :: def v973332.move (g : Equiv.Perm (v257026 N)) (Y : v973332 N) : v973332 N
w357961.v973332.w662836 def P.M64137 39 :: def v973332.w662836 (Y : v973332 N) (I : Finset N) : Prop
w357961.w006465 def P.M85227 106 :: def w006465 (Z : v973332 v642603) : Subgroup (w354531 v642603) where carrier
w357961.w010032 def P.M78890 88 :: def w010032 (p q s : ℝ) : Measure (ℝ × ℝ)
w357961.w016305 def P.M44549 27 :: def w016305 (_c : {c : ℝ // 0 < c}) (X : Type*)
w357961.w016441 def P.M17294 65 :: def w016441 : Prop
w357961.w023178.w392085 def P.M75980 13 :: def w023178.w392085 {L : Type*} [w694147 L] {f : ℝ → L} (h : w023178 f) : w560912 L
w357961.w026558 def P.M32970 28 :: def w026558 : Prop
w357961.w027489 def P.M69642 17 :: def w027489 {ι κ : Type} (t : Matrix κ ι ℚ) (N : ℝ) : Prop
w357961.w048932.v818434 def P.M64375 103 :: noncomputable def w048932.v818434 {P : Type} (x : w048932 P) : ℝ
w357961.w048932.w185712 def P.M64375 105 :: def w048932.w185712 {P : Type} (x : w048932 P) (N : ℝ) : Prop
w357961.w049128 def P.M64137 149 :: def w049128 {ρ κ : Type} [Fintype κ] (J : w473935 N) (s : w911996 N ρ κ) (sh : κ → ℝ) : Prop
w357961.w051120 def P.M60539 13 :: def w051120 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : Matrix κ ι R
w357961.w069126 def P.M07174 11 :: def w069126 : Prop
w357961.w082968 def P.M64137 145 :: noncomputable def w082968 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (w : Matrix ρ κ ℝ) : ℝ
w357961.w083718 def P.M89238 22 :: def w083718 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : ℝ
w357961.w104239 def P.M17294 22 :: def w104239 {M : w322504.{u} K} {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) : M.Sub ρ
w357961.w118812 def P.M97308 16 :: def w118812 (θ acc J H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop
w357961.w119258 def P.M64375 84 :: def w119258 [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop
w357961.w127576 def P.M17294 34 :: def w127576 {M : w322504.{u} K} (Q : w142571 N → Prop) (F : w142571 N → M.F) (I : Finset N) : Set (M.Sub Unit)
w357961.w127807 def P.M64375 26 :: def w127807 {ι : Type} [Fintype ι] {X : ι → V → Type} (T : ∀ i, (∀ v, X i v) → ℚ) (z : ∀ v, ∀ i, X i v) : ℚ
w357961.w135346 def P.M22871 22 :: def w135346 (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (z : ∀ v, Σ i, W i v) : ℚ
w357961.w137331 def P.M89238 29 :: def w137331 {A : Type} (y : A → M.F) (p : A × ℝ) : M.Sub Unit
w357961.w142571.pull def P.M52896 43 :: def w142571.pull (k : ℕ) (x : w142571 v642603) : w142571 w656522
w357961.w142571.v003468 def P.M85227 121 :: def w142571.v003468 (c : ℕ) (x : w142571 v642603) : w142571 v642603
w357961.w157601 def P.M36161 32 :: def w157601 : ℝ
w357961.w159699 def P.M17294 43 :: def w159699 {M : w322504.{u} K} (Q : w142571 N → Prop) (F : w142571 N → M.F) : Prop
w357961.w179921 def P.M33392 16 :: def w179921 (ι κ : Type) : Matrix ι (ι ⊕ κ) ℤ
w357961.w186463 def P.M64375 44 :: def w186463 [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (θ acc : ℝ) (J : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop
w357961.w219943 def P.M64375 150 :: def w219943 (O : w724855) : Prop
w357961.w223589 def P.M33392 21 :: def w223589 (R : Type) [CommRing R] {ι κ : Type} (e : ι ≃ κ) : Matrix κ ι R
w357961.w228818 def P.M89238 27 :: def w228818 (d b : ℝ) : ℝ
w357961.w246940 def P.M16933 20 :: noncomputable def w246940 (l : Fin 2 × Bool) : v297605
w357961.w250782 def P.M85227 36 :: def w250782 (I : Finset N) : Subgroup (Equiv.Perm (v257026 N)) where carrier
w357961.w253013 def P.M64137 35 :: def w253013 (I : Finset N) : v973332 N
w357961.w264436 def P.M22871 16 :: def w264436 {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} (T : ∀ i, (∀ v, X i v) → ℚ) (z : ∀ v, Σ i, X i v) : ℚ
w357961.w275510 def P.M02596 16 :: def w275510 (f : w473935 v642603) : Prop
w357961.w280625 def P.M22201 215 :: def w280625 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop
w357961.w303269 def P.M82827 30 :: def w303269 (O : w724855) : Prop
w357961.w313321 def P.M17294 38 :: def w313321 {M : w322504.{u} K} (Q : w142571 N → Prop) (F : w142571 N → M.F) : Prop
w357961.w322504.Indep def P.M69452 110 :: def w322504.Indep (M : w322504.{u} R) (𝒲 w611393 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop
w357961.w322504.v376620 def P.M03434 53 :: @[reducible] def w322504.v376620 {R : Type} [CommRing R] (M : w924590.{u} R) (h : w788805 M) : w322504.{u} R where tow924590
w357961.w336717 def P.M52418 77 :: def w336717 (A : ℝ) (p : E) : ℝ
w357961.w339124 def P.M80313 14 :: noncomputable def w339124 (l : w651222) : v297605
w357961.w354531 def P.M85227 42 :: def w354531 (N : Type) [w855532 N] [DecidableEq N] : Subgroup (Equiv.Perm (v257026 N)) where carrier
w357961.w356815 def P.M64375 20 :: def w356815 [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop
w357961.w372561 def P.M22201 295 :: def w372561 {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type) [∀ e, DecidableEq (A e)] (z : V → ∀ e, A e) : ℚ
w357961.w374491 def P.M86327 59 :: private def w374491 {M : Type} [DecidableEq M] (S : Finset V) (q : V) (c : ∀ v, X v → M) (T : (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ
w357961.w394675 def P.M69642 15 :: def w394675 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : Matrix κ ι ℤ
w357961.w426217 def P.M86327 41 :: def w426217 {M : ℕ} (S : Finset V) (q : V) (c : ∀ v, X v → Fin M) (T : (∀ v, X v) → ℚ) (z : ∀ v, X v × Fin M) : ℚ
w357961.w437487 def P.M24562 42 :: def w437487 {K : Type} [Field K] {M : w322504.{u} K} (Q : w142571 N → Prop) (F : w142571 N → M.F) : Set (M.Sub Unit)
w357961.w445076 def P.M17294 27 :: def w445076 {M : w322504.{u} K} (F : w142571 N → M.F) : w473935 N
w357961.w446596 def P.M90956 20 :: def w446596 {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] (v : Matrix ρ κ R) : Prop
w357961.w451035 def P.M64375 79 :: def w451035 (O : w724855) [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop
w357961.w472680 def P.M64375 33 :: def w472680 {A : Type} [DecidableEq A] (S : Finset V) (z : V → A) : ℚ
w357961.w474805 def P.M59042 14 :: def w474805 : Set Flat
w357961.w476846 def P.M76933 16 :: def w476846 (H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop
w357961.w478303 def P.M21843 37 :: def w478303 (Q : w142571 N → Prop) (f : w473935 N) : Prop
w357961.w480239 def P.M64137 183 :: noncomputable def w480239 (d ϑ : ℝ) : ℝ
w357961.w488702 def P.M64375 13 :: def w488702 [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (A : ∀ v, X v → Y v → ℚ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) : ℚ
w357961.w510657 def P.M69642 18 :: def w510657 {L : Type} [w694147 L] (y : w560912 L) (δ R : ℝ) : Prop
w357961.w515671 def P.M85227 83 :: def w515671 {α : Type} (I : Finset N) (f : v257026 N → α) (a : α) : ℕ
w357961.w522081 def P.M33392 23 :: def w522081 {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) : ℝ
w357961.w530411 def P.M64373 18 :: def w530411 {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ : Type} (A : Submodule R (ι → W)) (B : Submodule R (κ → W)) : Submodule R (ι ⊕ κ → W)
w357961.w530795.v485645 def P.M27266 23 :: def w530795.v485645 {M : w322504.{0} ℚ} {T : v556251} (b : w530795 M T) (hm : M.v296260 = 1) : w877358 (M.Sub Unit) where T
w357961.w536605 def P.M64137 52 :: noncomputable def w536605 (I : Finset N) (Y : v973332 N) : ℝ
w357961.w560912.w219048 def P.M49636 24 :: def w560912.w219048 {L : Type*} [w694147 L] (y : w560912 L) : w560912 L
w357961.w560912.w307669 def P.M33755 16 :: def w560912.w307669 (𝒰 : Ultrafilter I) (x : ∀ i, w560912 (L i)) : Prop
w357961.w585380 def P.M64137 198 :: noncomputable def w585380 (p q r a b : ℝ) : ℝ
w357961.w595371 def P.M64375 23 :: def w595371 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (z : ∀ v, X v × Y v) : ℚ
w357961.w647159 def P.M24562 44 :: def w647159 {K : Type} [Field K] {M : w322504.{u} K} (Q : w142571 N → Prop) (F : w142571 N → M.F) (p : {x // Q x} × ℝ) : M.Sub Unit
w357961.w656522 def P.M64137 17 :: def w656522 : Type
w357961.w663204 def P.M64137 44 :: def w663204 (g : Equiv.Perm (v257026 N)) : Prop
w357961.w704412 def P.M89238 20 :: def w704412 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) : ℝ
w357961.w714832 def P.M52418 13 :: def w714832 (μ : I → Measure E) (l : Filter I) (γ : Measure E) : Prop
w357961.w716417 def P.M03059 16 :: def w716417 (R : Subring ℚ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop
w357961.w724855.v233276 def P.M64375 55 :: def w724855.v233276 : w724855 where mem
w357961.w724855.w670384 def P.M64375 61 :: def w724855.w670384 (A : ℕ) (hA : 1 ≤ A) : w724855 where mem
w357961.w729668 def P.M35571 17 :: def w729668 (en : E → Bool → V) (v : V) (y y' : ∀ e, A e) : Prop
w357961.w737099.v080867 def P.M32970 20 :: noncomputable def w737099.v080867 {N : ℕ} (t : w737099 N) (x : Fin 4 → Fin (2 ^ N)) : ℝ
w357961.w738040.w206993 def P.M25422 39 :: def w738040.w206993 {R : Type} [CommRing R] (N : w738040.{u} R) (φ : ℝ) (ι : Type) [Fintype ι] : N.tov747052.Sub ι
w357961.w746401 def P.M32970 24 :: def w746401 (N J : ℕ) (θ acc : ℝ) : Prop
w357961.w747749 def P.M32970 11 :: def w747749 (N : ℕ) (x : Fin 4 → Fin (2 ^ N)) : ℤ
w357961.w756613.eval def P.M90956 83 :: def w756613.eval {M : v747052.{u} R} (U : A → M.Sub Unit) : ∀ {ι : Type} [Fintype ι], w756613 R A ι → M.Sub ι
w357961.w762154 def P.M21928 22 :: def w762154 : Submodule R (ι → κ → W) ≃o Submodule R (ι × κ → W)
w357961.w766327 def P.M33949 16 :: def w766327 (f : Nat.Primes → ℝ≥0∞) : Prop
w357961.w774012 def P.M78890 40 :: def w774012 (ν : Measure (ℝ × ℝ)) : Prop
w357961.w780338 def P.M64375 40 :: def w780338 [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (A : ∀ v, X v → Y v → SignType) (T : (∀ v, Y v) → ℚ) : (∀ v, X v) → ℚ
w357961.w788089 def P.M33392 18 :: def w788089 (ι κ : Type) : Matrix (ι ⊕ κ) κ ℤ
w357961.w795022 def P.M64375 36 :: def w795022 {A : Type} (u : V) (G : A → (∀ v, X v) → ℚ) (z : ∀ v, X v × A) : ℚ
w357961.w801853.eval def P.M90956 91 :: def w801853.eval {M : v747052.{u} R} (U : A → M.Sub Unit) : ∀ {ι : Type} [Fintype ι], w801853 R A ι → M.Sub ι
w357961.w803745 def P.M89238 18 :: def w803745 [DecidableEq ρ] (v : Matrix ρ κ ℤ) : Prop
w357961.w816265.v008408 def P.M45230 19 :: def w816265.v008408 (W : w816265) (μ : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ)
w357961.w816265.w514595 def P.M45230 18 :: def w816265.w514595 (W : ℕ → w816265) : Prop
w357961.w830773 def P.M05780 23 :: def w830773 (w573381 : w803745 v) (y : κ → M.F) (β : κ → ℝ) : w560912 (M.Sub ρ)
w357961.w856709 def P.M32970 32 :: def w856709 : Prop
w357961.w857491 def P.M64375 29 :: def w857491 (n : ℕ) (T : (∀ v, X v) → ℚ) (z : ∀ v, Fin n → X v) : ℚ
w357961.w869914 def P.M21928 16 :: def w869914 (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R
w357961.w894435 def P.M69642 13 :: def w894435 (m : ℕ) : ℝ
w357961.w895936.pow def P.M73749 261 :: def w895936.pow {m : ℕ} (c : w895936 m) (x : Fin m → w142571 v642603) : w142571 v642603
w357961.w900195.w957108 def P.M61825 26 :: private def w900195.w957108 {R T : Type} [CommRing R] [Preorder T] [OrderTop T] (r : w900195 R T) : w573529.w911336 R T where N a t
w357961.w915910.v892800 def P.M64361 29 :: def w915910.v892800 (m : w915910 v642603) (J : w473935 v642603) : Prop
w357961.w924590.v376620 def P.M03434 41 :: @[reducible] def w924590.v376620 {R : Type} [CommRing R] (M : v747052.{u} R) (rel : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → ℝ≥0∞) (h : w433160 M rel) : w924590.{u} R where tov747052
w357961.w953428 def P.M78890 38 :: def w953428 (ν : Measure (ℝ × ℝ)) (s t : ℝ) : ℝ
w357961.w973788 def P.M95557 13 :: def w973788 {I : Type*} (𝒰 : Ultrafilter I) (f : I → ℝ) : ℝ
w357961.w990057 def P.M65319 19 :: def w990057 (u ϑ : ℝ) : ℚ
w357961.w996693 def P.M64373 79 :: def w996693 (R : Type) [CommRing R] (f : κ → ι) : Matrix κ ι R
w357961.w997575 def P.M69642 14 :: def w997575 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : ℕ
w357961.w756613 inductive P.M90956 66 :: inductive w756613 (R : Type) [CommRing R] (A : Type) : ∀ (ι : Type) [Fintype ι], Type 1
w357961.w801853 inductive P.M90956 74 :: inductive w801853 (R : Type) [CommRing R] (A : Type) : ∀ (ι : Type) [Fintype ι], Type 1
w357961.Flat structure P.M82827 15 :: structure Flat extends v412880 v297605 where w749239 : ∀ p q, tov412880.d p q = dist p q
w357961.v000409 structure P.M15592 15 :: structure v000409 {R : Type} [CommRing R] (M : w961244.{u} R) (A : Type) where U : A → M.tov747052.Sub Unit o : A σ : ℝ → A → A isom : ∀ s, w290682 U (U ∘ σ s) w005072 : ∀ s t a, U (σ (s + t) a) = U (σ s (σ t a)) w871329 : ∀ a, U (σ 0 a) = U a fin : ∀ a, M.rel
w357961.v208099 structure P.M24562 37 :: structure v208099 (Q : w142571 N → Prop) (J : w473935 N) (M : w322504.{0} ℚ) (F : w142571 N → M.F) : Prop where mass : M.v296260 = 1 zero : F w142571.v665726 = 0 deg : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 N ρ κ), s.v225906 Q → w4
w357961.v354363 structure P.M21843 28 :: structure v354363 (Q : w142571 N → Prop) (J f : w473935 N) : Prop where w727006 : v602443 Q f le : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 N ρ κ), s.v225906 Q → f s ≤ J s
w357961.v359527 structure P.M02596 21 :: structure v359527 extends w722610 where normal : ∀ x x' : w142571 v642603, x.v818032 → x'.v818032 → ∃ p q r, ∀ a b, w322504.w553964 (M
w357961.v412880 structure P.M64375 108 :: structure v412880 (P : Type) where val : w048932 P → ℝ zero : ∀ {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (y : V → P), val (w156992 (0 : (∀ v, X v) → ℚ) y) = 0 mono : ∀ {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀
w357961.v556251 structure P.M52314 15 :: structure v556251 extends w738040.{0} ℤ where C : ∀ (ι : Type) [Fintype ι], Sublattice (tov747052.Sub ι) w455080 : ∀ ι [Fintype ι], L ι ≤ C ι bot_mem' : ∀ ι [Fintype ι], ⊥ ∈ C ι w944867 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ C ι, S.map t ∈
w357961.v602443 structure P.M64137 152 :: structure v602443 (Q : w142571 N → Prop) (f : w473935 N) : Prop where add : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : w911996 N ρ κ) (s' : w911996 N ρ' κ'), s.v225906 Q → s'.v225906 Q → f (s.v0
w357961.v622112 structure P.M33392 45 :: structure v622112 (A : v746865) where deg : ∀ {ι : Type} [Fintype ι], A.M.Sub ι → ℝ summable : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι), A.v968609 S → A.w752167 t S ≠ ∞ nonpos : ∀ {ι} [Fintype ι] (S : A.M.Sub ι), A.v968609 S → deg S ≤
w357961.v746865 structure P.M32461 26 :: structure v746865 extends w058570 ℚ where prod : w313321 w142571.v818032 F dense : ∀ ι [Fintype ι] (S : M.Sub ι), ∀ ε > 0, ∃ S', tow058570.v968609 S' ∧ w919496.v560712 S S' < ε pl : Nat.Primes → w877358 (M.Sub Unit) w174101 : ∀ ℓ, (pl ℓ).B = Set.univ w282760 :
w357961.v747052 structure P.M52415 13 :: structure v747052 (R : Type) [CommRing R] : Type (max 1 (u + 1)) where W : Type u [w517436 : AddCommGroup W] [mod : Module R W] D : ∀ ι : Type, Set (Submodule R (ι → W)) bot_mem : ∀ ι [Fintype ι], ⊥ ∈ D ι inf_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → 
w357961.v747052.v556251 structure P.M69452 23 :: structure v747052.v556251 {M : v747052.{u} R} (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop where bot : ∀ ι [Fintype ι], ⊥ ∈ 𝒲 ι inf : ∀ {ι} [Fintype ι], ∀ A ∈ 𝒲 ι, ∀ B ∈ 𝒲 ι, A ⊓ B ∈ 𝒲 ι sup : ∀ {ι} [Fintype ι], ∀ A ∈ 𝒲 ι, ∀ B ∈ 𝒲 ι, A ⊔ B ∈ 𝒲 ι map : 
w357961.v747052.w696799 structure P.M52415 88 :: structure v747052.w696799 {R : Type} [CommRing R] (G : Type) [Group G] (M : v747052.{u} R) where hom : G → M.Hom M one : ∀ ι [Fintype ι] A, (hom 1).app ι A = A mul : ∀ g h ι [Fintype ι] A, (hom (g * h)).app ι A = (hom g).app ι ((hom h).app ι A)
w357961.v760493 structure P.M48605 16 :: structure v760493 (A : w058570 ℚ) {T : v556251} (b : w530795 A.M T) (K : Type) [Field K] where res : w058570 K red : ∀ {ι : Type} [Fintype ι], A.M.Sub ι →o res.M.Sub ι w884336 : ∀ {ι} [Fintype ι] (S : A.M.Sub ι), w322504.w553964 (M
w357961.v827334 structure P.M17294 50 :: structure v827334 where M : w322504.{0} ℚ mass : M.v296260 = 1 F : w142571 w656522 → M.F move : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → w142571 w656522) (a : κ → ℝ) (g : Equiv.Perm (v257026 w656522)), (∀ i, (x i).v887503) → w663204 g
w357961.v887503 structure P.M31031 15 :: @[ext] structure v887503 (L : Type*) [Lattice L] [w529494 L] where pt : L chain : ∀ s, 0 ≤ s → pt ≤ w529494.shift s pt w342715 : IntegrableOn (fun r => w919496.rel pt (w529494.shift r w529494.base)) (Set.Ioi 0) w217880 : IntegrableOn (fun r => w919496.rel w529
w357961.w023178 structure P.M81685 22 :: structure w023178 {L : Type*} [w694147 L] (step : ℝ → L) : Prop where anti : Antitone step left : ∀ a, step a = ⨅ b ∈ Set.Iio a, step b top : ⨆ a, step a = ⊤ bot : ⨅ a, step a = ⊥ w143785 : IntegrableOn (fun a => a * val (step a)) (Set.Ioi 0) w394606 : Integra
w357961.w039973 structure P.M82827 40 :: structure w039973 where K : Set Flat closed : IsClosed K w475112 : ∀ G ∈ K, G.w735106 F : Flat mem : F ∈ K minimal : ∀ G ∈ K, G.w098372 F.tov412880 → G = F liouville : ∀ (L : List (w048932 v297605)) (δ κ : ℝ), (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) → 0 < δ → 0 < κ → ∃ C 
w357961.w048932 structure P.M64375 88 :: structure w048932 (P : Type) : Type 1 where V : Type X : V → Type [w091526 : Fintype V] [w121722 : DecidableEq V] [w433045 : ∀ v, Fintype (X v)] T : (∀ v, X v) → ℚ y : V → P
w357961.w058570 structure P.M35644 23 :: structure w058570 (K : Type) [Field K] where M : w322504.{0} K mass : M.v296260 = 1 F : w142571 v642603 → M.F act : v747052.w696799 (w354531 v642603) M.tov747052 w610832 : ∀ g ι [Fintype ι] (S : M.Sub ι), w322504.w553964 (M
w357961.w243668 structure P.M12190 20 :: structure w243668 (A : v746865) (σ : w584766) where m : ℕ → ℕ S : ∀ J, A.M.Sub (Fin (m J)) t : ∀ J, Matrix Unit (Fin (m J)) ℚ word : ∀ J, A.v968609 (S J) rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter 
w357961.w304782 structure P.M23182 68 :: structure w304782 {L : Type*} [w694147 L] (𝒜 ℬ : Sublattice L) : Prop where bot : ⊥ ∈ 𝒜 top : ⊤ ∈ 𝒜 bot' : ⊥ ∈ ℬ top' : ⊤ ∈ ℬ mul : ∀ U ∈ 𝒜, ∀ V ∈ ℬ, val (U ⊓ V) = val U * val V
w357961.w322504 structure P.M03434 31 :: structure w322504 (R : Type) [CommRing R] extends w961244.{u} R where fin : rel (⊤ : tov747052.Sub Unit) ⊥ ≠ ∞
w357961.w322504.BaseChange structure P.M88240 16 :: structure w322504.BaseChange {K K' : Type} [Field K] [Field K'] [Algebra K K'] (M : w322504.{u} K) (N : w322504.{u} K') where app : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (N.Sub ι) w694423 : ∀ ι [Fintype ι] A, w322504.w553964 (app ι A) = w322504
w357961.w420018 structure P.M25147 17 :: structure w420018 (Ω : Type*) [MeasurableSpace Ω] (L : Type*) [w694147 L] where ν : Measure Ω fin : IsFiniteMeasure ν cell : Set Ω → L w600719 : cell Set.univ = ⊤ w391559 : ∀ E F, MeasurableSet E → MeasurableSet F → cell (E ∩ F) = cell E ⊓ cell F w816944 : ∀ E
w357961.w433160 structure P.M03434 34 :: structure w433160 {R : Type} [CommRing R] (M : v747052.{u} R) (rel : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → ℝ≥0∞) : Prop where w644840 : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → rel A B = 0 w961613 : ∀ {ι} [Fintype ι] (A B : M.Sub ι), rel A (A ⊓ B) = 
w357961.w481926 structure P.M47387 12 :: structure w481926 {L : Type*} [w694147 L] (𝒟 : Set L) : Prop where top : ⊤ ∈ 𝒟 bot : ⊥ ∈ 𝒟 sup : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊔ b ∈ 𝒟 inf : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊓ b ∈ 𝒟 lim : ∀ a, (∀ ε > 0, ∃ b ∈ 𝒟, w919496.v560712 a b < ε) → a ∈ 𝒟
w357961.w492976 structure P.M64137 138 :: structure w492976 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (sh : κ → ℝ) (w : Matrix ρ κ ℝ) : Prop where nonneg : ∀ j i, 0 ≤ w j i supp : ∀ j i, v j i = 0 → w j i = 0 row : ∀ j, ∑ i, w j i = 1 col : ∀ i, ∑ j, w j i = sh i
w357961.w518198 structure P.M73749 207 :: structure w518198 (Q : w142571 N → Prop) : Prop where plus : ∀ {x}, Q x → x.v818032 zero : Q w142571.v665726 scale : ∀ {x} {ξ : ℝ}, Q x → 0 < ξ → Q (x.v563462 ξ) add : ∀ {x x' I I'}, Q x → Q x' → x.w892331 I → x'.w892331 I' → Disjoint I I' → Q (x.add x') move 
w357961.w520108 structure P.M52415 92 :: structure w520108 (R : Type) [CommRing R] (W : Type u) [AddCommGroup W] [Module R W] (D : ∀ ι : Type, Set (Submodule R (ι → W))) : Prop where bot_mem : ∀ ι [Fintype ι], ⊥ ∈ D ι inf_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊓ B ∈ D ι sup_mem : ∀ {ι} 
w357961.w530795 structure P.M12628 18 :: structure w530795 (M : w322504.{0} ℚ) (T : v556251) where w199037 : ∀ {ι : Type} [Fintype ι], M.Sub ι →o T.Sub ι pure : ∀ {ι} [Fintype ι] (S : M.Sub ι), T.v229830 (w199037 S) ∧ T.v857391 (w199037 S) = w322504.w553964 S w530411 : ∀ {ι κ} [Fintype ι] [Fintype κ]
w357961.w560912 structure P.M81685 13 :: @[ext] structure w560912 (L : Type*) [w694147 L] where step : ℝ → L anti : Antitone step left : ∀ a, step a = ⨅ b ∈ Set.Iio a, step b top : ⨆ a, step a = ⊤ bot : ⨅ a, step a = ⊥ w143785 : IntegrableOn (fun a => a * val (step a)) (Set.Ioi 0) w394606 : Integrabl
w357961.w584766 structure P.M65319 13 :: structure w584766 where 𝒰 : Ultrafilter ℕ le : (𝒰 : Filter ℕ) ≤ atTop u : ℕ → ℝ w578772 : Tendsto u 𝒰 atTop
w357961.w615083 structure P.M64375 145 :: structure w615083 (P : Type) extends v412880 P where w281695 : P → P → ℝ → P w765257 : ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1, tov412880.d p (w281695 p q r) = r * tov412880.d p q ∧ tov412880.d (w281695 p q r) q = (1 - r) * tov412880.d p q
w357961.w666622 structure P.M26168 12 :: structure w666622 (F : ℝ → ℝ) : Prop where w766448 : Measurable F bdd : ∃ B, ∀ x, |F x| ≤ B
w357961.w694147.v821677 structure P.M97898 15 :: structure w694147.v821677 {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, w694147 (L i)] (N : Type u) [w694147 N] where cls : LatticeHom (∀ i, L i) N surj : Function.Surjective cls w165905 : ∀ a, val (cls a) = w973788 𝒰 fun i => val (a i) bdd : ∃ C, ∀ᶠ i
w357961.w722610 structure P.M64361 15 :: structure w722610 where J : w473935 v642603 Δ : ℕ → w473935 v642603 M : w322504.{0} ℚ F : w142571 v642603 → M.F model : w887255 w142571.v818032 J Δ rep : v208099 w142571.v818032 J M F gen : ∀ (ι : Type) [Fintype ι], M.w056596 (w437487 w142571.v818032 F) ι = Se
w357961.w724855 structure P.M64375 49 :: structure w724855 where mem : Set (ℝ → ℝ) const : ∀ n₀ : ℝ, (fun _ => n₀) ∈ mem max : ∀ f ∈ mem, ∀ g ∈ mem, ∃ h ∈ mem, ∀ C ≥ 1, f C ≤ h C ∧ g C ≤ h C lin : ∀ f ∈ mem, ∀ K ≥ (1 : ℝ), ∃ h ∈ mem, ∀ C ≥ 1, K * f (K * C) + K * C ≤ h C
w357961.w733841 structure P.M21843 19 :: structure w733841 (Q : w142571 N → Prop) (f : w473935 N) where T : v556251 U : w142571 N → T.Sub Unit U_zero : U w142571.v665726 = T.o mem : ∀ x, Q x → U x ∈ T.C Unit gen : T.tow738040.v893965 fun p : {x // Q x} × ℝ => T.w857491 p.2 (U p.1.1) value : ∀ {ρ κ : 
w357961.w737099 structure P.M32970 14 :: structure w737099 (N : ℕ) where p : ℕ hp : p ≤ N h : ℕ table : Fin 4 → Fin (2 ^ N) → Fin (2 ^ p) → Fin (2 ^ (N - p)) → SignType
w357961.w738040 structure P.M24585 15 :: structure w738040 (R : Type) [CommRing R] extends w961244.{u} R where o : tov747052.Sub Unit L : ∀ (ι : Type) [Fintype ι], Sublattice (tov747052.Sub ι) w217317 : ∀ ι [Fintype ι], o.pow ι ∈ L ι fin : ∀ {ι} [Fintype ι], ∀ A ∈ L ι, rel A (o.pow ι) ≠ ∞ ∧ rel (o.po
w357961.w738040.v463352 structure P.M25422 46 :: structure w738040.v463352 {R : Type} [CommRing R] (N N' : w738040.{u} R) where e : ∀ (ι : Type) [Fintype ι], N.L ι ≃o N'.L ι rel : ∀ ι [Fintype ι] (A B : N.L ι), N'.rel (e ι A).1 (e ι B).1 = N.rel A.1 B.1 o : ∀ ι [Fintype ι], e ι ⟨_, N.w217317 ι⟩ = ⟨_, N'.w217
w357961.w738040.w733139 structure P.M25422 41 :: structure w738040.w733139 {R : Type} [CommRing R] (N : w738040.{u} R) : Prop where chain : ∀ s, 0 ≤ s → ∀ ι [Fintype ι] (A : N.L ι), A ≤ N.shift s ι A tails : ∀ {ι} [Fintype ι], ∀ A ∈ N.L ι, Tendsto (fun φ : ℝ => N.rel A (N.w206993 (-φ) ι) + N.rel (N.w206993 φ
w357961.w757818 structure P.M48067 14 :: structure w757818 (Q : w142571 N → Prop) where x : w142571 N mem : Q x β : ℝ
w357961.w788805 structure P.M03434 49 :: structure w788805 {R : Type} [CommRing R] (M : w924590.{u} R) : Prop where strict : ∀ {ι} [Fintype ι] {A B : M.tov747052.Sub ι}, M.rel A B = 0 → A ≤ B complete : M.v875870 fin : M.rel (⊤ : M.tov747052.Sub Unit) ⊥ ≠ ∞
w357961.w791443 structure P.M25422 15 :: structure w791443 (T : Type) [Preorder T] where o : T sh : ℝ → T → T w005267 : ∀ ϑ, Monotone (sh ϑ) w806064 : ∀ ϑ w769879 l, sh w769879 (sh ϑ l) ≤ sh (ϑ + w769879) l ∧ sh (ϑ + w769879) l ≤ sh w769879 (sh ϑ l) w842307 : ∀ l, sh 0 l ≤ l w836975 : ∀ ϑ, 0 ≤ ϑ → ∀ 
w357961.w816265 structure P.M73749 288 :: structure w816265 where s : Finset ℕ w : ℕ → ℝ pos : ∀ c ∈ s, 0 < w c sq : ∑ c ∈ s, w c ^ 2 = 1
w357961.w843695 structure P.M36002 66 :: structure w843695 {I : Type*} (l : Filter I) (W : I → w816265) (f f' : w473935 v642603) : Prop where tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 v642603 ρ κ), s.v225906 w142571.v818032 → Tendsto (fun i => f (s.w809305 (W i).v6
w357961.w857404 structure P.M08261 14 :: structure w857404 {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)] (o : ∀ i, X i) (s : I → ℝ) where val : ∀ i, X i bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (val i) (o i) ≤ C
w357961.w877358 structure P.M18843 25 :: structure w877358 (𝔏 : Type) [w694147 𝔏] where T : v556251 w136977 : v296260 𝔏 = 1 w199037 : 𝔏 →o T.tov747052.Sub Unit pure : ∀ S, T.v229830 (w199037 S) w324993 : ∀ S, T.v857391 (w199037 S) = val S B : Set T.tow738040.X w014900 : w248633 B w893878 : w560912 𝔏 
w357961.w887255 structure P.M64137 186 :: structure w887255 (Q : w142571 N → Prop) (J : w473935 N) (Δ : ℕ → w473935 N) : Prop where w727006 : v602443 Q J w071617 : w988133 Q J Δ unit : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] (s : w911996 N ρ κ) (i : κ) (q : ℤ), q ≠ 0 → s
w357961.w895936 structure P.M73749 250 :: structure w895936 (m : ℕ) where I : Fin m → Finset v642603 w821279 : Pairwise fun j j' => Disjoint (I j) (I j') q : Fin m → ℕ pos : ∀ j, 0 < q j g : ∀ j, Fin (q j) → w354531 v642603 I' : ∀ j, Fin (q j) → Finset v642603 w727026 : ∀ j k, v973332.move (g j k).1 (
w357961.w900195 structure P.M61825 15 :: structure w900195 (R : Type) [CommRing R] (T : Type) [Preorder T] where rk : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], (κ → T) → (ι → T) → Matrix κ ι R → ℝ≥0 w106771 : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → T) (a : ι → T), rk b a 0 = 0 w965123 : ∀ {ι κ μ} [Fin
w357961.w911996 structure P.M64137 100 :: structure w911996 (N : Type) [w855532 N] (ρ κ : Type) where v : Matrix ρ κ ℤ x : κ → w142571 N β : κ → ℝ
w357961.w915910 structure P.M24562 19 :: structure w915910 (N : Type) [w855532 N] [DecidableEq N] where M : w322504.{0} ℚ mass : M.v296260 = 1 F : w142571 N → M.F move : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → w142571 N) (a : κ → ℝ) (g : Equiv.Perm (v257026 N)), (∀ i, (x i)
w357961.w924590 structure P.M03434 13 :: structure w924590 (R : Type) [CommRing R] extends v747052.{u} R where rel : ∀ {ι : Type} [Fintype ι], tov747052.Sub ι → tov747052.Sub ι → ℝ≥0∞ w644840 : ∀ {ι} [Fintype ι] {A B : tov747052.Sub ι}, A ≤ B → rel A B = 0 w961613 : ∀ {ι} [Fintype ι] (A B : tov747052
w357961.w924590.v875870 structure P.M03434 21 :: structure w924590.v875870 {R : Type} [CommRing R] (M : w924590.{u} R) : Prop where up : ∀ {ι} [Fintype ι] (A : ℕ → M.tov747052.Sub ι), Monotone A → (⨆ n, M.rel (A n) (A 0)) ≠ ∞ → ∃ B, (∀ n, M.rel (A n) B = 0) ∧ Tendsto (fun n => M.rel B (A n)) atTop (𝓝 0) down
w357961.w961244 structure P.M03434 27 :: structure w961244 (R : Type) [CommRing R] extends w924590.{u} R where strict : ∀ {ι} [Fintype ι] {A B : tov747052.Sub ι}, rel A B = 0 → A ≤ B complete : tow924590.v875870
w357961.w972188 structure P.M46146 97 :: structure w972188 (ν : Measure Ω) (f : Ω → ℝ) : Prop where w766448 : Measurable f int : ∀ n : ℕ, Integrable (fun ω => |f ω| ^ n) ν
w357961.w988133 structure P.M64137 173 :: structure w988133 (Q : w142571 N → Prop) (J : w473935 N) (Δ : ℕ → w473935 N) : Prop where w727006 : ∀ ℓ, ℓ.Prime → v602443 Q (Δ ℓ) prime : ∀ ℓ : ℕ, ℓ.Prime → ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] (s : w911996 N ρ κ) (i : κ), s.
w357961.w990675 structure P.M26168 16 :: structure w990675 (f f' : ℝ → ℝ) (L : ℝ) : Prop where w107538 : ∀ x, HasDerivAt f (f' x) x bdd : w666622 f w649207 : w666622 f' w994276 : ∀ x y, |f' x - f' y| ≤ L * |x - y|



---

## Assistant

_Thinking:_

Mapping the root-level foundation files and their roles in the w357961 architecture.

_Thinking:_

Extending the lattice structure with relative distance, finiteness, and integrable random-variable representations.

**Tool: read**

**Input:**
```json
{
  "path": "Arithmetic/project-06/src/P/M25666.lean",
  "limit": 80
}
```

Read file Arithmetic/project-06/src/P/M25666.lean, lines 1-80
1: module
2: public import P.M01398
3: 
4: @[expose] public section
5: 
6: namespace w387988
7: 
8: open UpperHalfPlane Matrix Real
9: open scoped MatrixGroups NNReal
10: 
11: noncomputable def w177084 (τ : ℍ) : PeriodPair where
12:   ω₁ := 1
13:   ω₂ := τ
14:   indep := by
15:     refine LinearIndependent.pair_iff.2 fun s t h => ?_
16:     have h2 := congrArg Complex.im h
17:     have h1 := congrArg Complex.re h
18:     simp only [Complex.real_smul, mul_one, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
19:       coe_re, Complex.ofReal_im, coe_im, zero_mul, sub_zero, Complex.zero_re, Complex.add_im,
20:       Complex.mul_im, add_zero, zero_add, Complex.zero_im, mul_eq_zero] at h1 h2
21:     have ht : t = 0 := by
22:       rcases h2 with h2 | h2
23:       · exact h2
24:       · exact absurd h2 τ.im_pos.ne'
25:     subst ht
26:     simpa using h1
27: 
28: noncomputable def w030968 (p : ℕ) (v : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
29:   (((v 0).val : ℂ) - ((v 1).val : ℂ) * τ) / p
30: 
31: noncomputable def w235363 (τ : ℍ) : ℂ := 12 * (w177084 τ).g₂
32: 
33: noncomputable def w325411 (τ : ℍ) : ℂ := 216 * (w177084 τ).g₃
34: 
35: noncomputable def w062041 (τ : ℍ) : ℂ := (w235363 τ ^ 3 - w325411 τ ^ 2) / 1728
36: 
37: noncomputable def w383786 (τ : ℍ) : ℂ := w235363 τ ^ 3 / w062041 τ
38: 
39: noncomputable def w102959 (p : ℕ) (v : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
40:   (w177084 τ).weierstrassP (w030968 p v τ)
41: 
42: noncomputable def w709496 (k : Fin 3) (p : ℕ) (v : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
43:   match k with
44:   | 0 => w235363 τ * w325411 τ * w102959 p v τ / w062041 τ
45:   | 1 => w235363 τ ^ 2 * w102959 p v τ ^ 2 / w062041 τ
46:   | 2 => w325411 τ * w102959 p v τ ^ 3 / w062041 τ
47: 
48: def w258430 (k : Fin 3) (p : ℕ) : ℕ := (12 * p) ^ (k.val + 1)
49: 
50: noncomputable def w996617 (p : ℕ) [NeZero p] : ℂ := ZMod.stdAddChar (1 : ZMod p)
51: 
52: noncomputable def w579167 (p : ℕ) (a b : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
53:   (w102959 p a τ - w102959 p b τ) ^ 12 / w062041 τ ^ 2
54: 
55: def w871048 : Prop :=
56:   (∀ z : ℂ, ∃ τ : ℍ, w949631 τ = z) ∧ ∀ τ₁ τ₂ : ℍ, w949631 τ₁ = w949631 τ₂ ↔ ∃ g : SL(2, ℤ), g • τ₁ = τ₂
57: 
58: def w828645 : Prop :=
59:   ∀ τ₀ : ℍ, analyticOrderAt (fun z : ℂ => w949631 (ofComplex z) - w949631 τ₀) (τ₀ : ℂ) =
60:     if w949631 τ₀ = 0 then 3 else if w949631 τ₀ = 1728 then 2 else 1
61: 
62: def w303052 : Prop :=
63:   ∀ τ ∈ ModularGroup.fd, |log⁺ ‖w949631 τ‖ - 2 * π * τ.im| ≤ 100
64: 
65: def w207341 : Prop := ∀ τ : ℍ, w383786 τ = w949631 τ
66: 
67: def w341627 : Prop :=
68:   ∀ (k : Fin 3) (p : ℕ) [Fact p.Prime] (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) (τ : ℍ),
69:     w709496 k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) = w709496 k p v τ
70: 
71: def w032589 : Prop :=
72:   ∀ (k : Fin 3) (p : ℕ) [Fact p.Prime] (v : Fin 2 → ZMod p), v ≠ 0 → ∃ β : ℕ → ℂ,
73:     (∀ n, β n ∈ w012249 p) ∧
74:       w935909 p p (fun τ => w258430 k p * w709496 k p v τ) β
75: 
76: def w673922 : Prop :=
77:   ∀ (k : Fin 3) (p : ℕ) [Fact p.Prime] (v : Fin 2 → ZMod p) (s : ZMod p) (σ : ℂ ≃+* ℂ)
78:     (β β' : ℕ → ℂ), v ≠ 0 → s ≠ 0 → σ (w996617 p) = w996617 p ^ s.val →
79:     w935909 p p (fun τ => w258430 k p * w709496 k p v τ) β →
80:     w935909 p p (fun τ => w258430 k p * w709496 k p ![s * v 0, v 1] τ) β' →
[Output truncated. Continue reading with offset: 81]

**Tool: read**

**Input:**
```json
{
  "path": "Arithmetic/project-05/src/P/M29757.lean",
  "limit": 80
}
```

Read file Arithmetic/project-05/src/P/M29757.lean, lines 1-80
1: module
2: public import P.M48776
3: 
4: @[expose] public section
5: 
6: namespace w387988
7: 
8: open w351061
9: 
10: def w877464 : Prop := ∀ m : ℕ, w856042 m = UniqueFactorizationMonoid.radical m
11: 
12: def w443720 : Prop :=
13:   (∀ m n : ℕ, w856042 (m * n) ≤ w856042 m * w856042 n) ∧ (∀ m k : ℕ, 0 < k → w856042 (m ^ k) = w856042 m) ∧
14:     (∀ m : ℕ, 0 < m → w856042 m ≤ m) ∧ (∀ m n : ℕ, m ∣ n → n ≠ 0 → w856042 m ≤ w856042 n)
15: 
16: def w418395 : Prop := ∀ k n : ℕ, w223414 k n → w856042 n ^ k ≤ n
17: 
18: def w178581 : Prop :=
19:   ∀ m y : ℕ, m ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ m → p ≤ y) → w856042 m ≤ 4 ^ y
20: 
21: def w084471 : Prop := ∀ ε K K' : ℝ, K ≤ K' → w481361 ε K → w481361 ε K'
22: 
23: def w509468 : Prop :=
24:   ∀ p q r : ℕ, 0 < p → 0 < q → 0 < r → (1 : ℚ) / p + 1 / q + 1 / r < 1 →
25:     (1 : ℚ) / p + 1 / q + 1 / r ≤ 41 / 42
26: 
27: def w870577 : Prop :=
28:   ∀ P : Polynomial ℤ, 2 ≤ P.natDegree → ∃ R : Polynomial ℤ, R.natDegree ≤ P.natDegree - 2 ∧
29:     ∀ x : ℤ, (P.natDegree : ℤ) ^ P.natDegree * P.leadingCoeff ^ (P.natDegree - 1) * P.eval x =
30:       (P.natDegree * P.leadingCoeff * x + P.coeff (P.natDegree - 1)) ^ P.natDegree +
31:         R.eval (P.natDegree * P.leadingCoeff * x + P.coeff (P.natDegree - 1))
32: 
33: def w502391 : Prop :=
34:   ∀ (c z : ℤ) (d n : ℕ), 2 ≤ d → c ≠ 0 → c * (Nat.factorial n : ℤ) = z ^ d → n < 2 * c.natAbs
35: 
36: def w801756 : Prop :=
37:   ∀ n : ℕ, (2 * (Nat.fib (n + 1) : ℤ) - Nat.fib n) ^ 2 = 5 * (Nat.fib n : ℤ) ^ 2 + 4 * (-1) ^ n
38: 
39: def w757707 : Prop :=
40:   ∀ a n p : ℕ, 2 ≤ a → p.Prime → p ∣ a ^ n - 1 → ¬ p ^ 2 ∣ a ^ n - 1 →
41:     ¬ p ∣ a ∧ a ^ (p - 1) % p ^ 2 ≠ 1
42: 
43: def w602980 : Prop :=
44:   ∀ h : ℝ, 0 < h → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ h
45: 
46: def w804813 (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors.filter (fun p => m.factorization p = 1), p
47: 
48: def w170786 (ε K : ℝ) : Prop :=
49:   ∀ a b c : ℤ, a + b + c = 0 → a ≠ 0 → b ≠ 0 → c ≠ 0 →
50:     ((max |a| (max |b| |c|) : ℤ) : ℝ) ≤ K * (Int.gcd a b : ℝ) *
51:       (w325333 (a / (Int.gcd a b : ℤ) * (b / (Int.gcd a b : ℤ)) * (c / (Int.gcd a b : ℤ))) : ℝ) ^
52:         (1 + ε)
53: 
54: def w659009 (ε K : ℝ) : Prop :=
55:   ∀ (A B x y : ℤ) (m n : ℕ), A ≠ 0 → B ≠ 0 → x ≠ 0 → y ≠ 0 → 1 ≤ m → 1 ≤ n →
56:     A * x ^ m - B * y ^ n ≠ 0 →
57:     (max |(A : ℝ) * (x : ℝ) ^ m| |(B : ℝ) * (y : ℝ) ^ n|) ^ (1 - (1 + ε) * ((1 : ℝ) / m + 1 / n)) ≤
58:       K * ((w325333 (A * B) : ℝ) * |((A * x ^ m - B * y ^ n : ℤ) : ℝ)|) ^ (1 + ε)
59: 
60: def w052222 (ε K : ℝ) : Prop :=
61:   ∀ (A B C u v w : ℤ) (p q r : ℕ), 1 ≤ p → 1 ≤ q → 1 ≤ r → A * B * C * u * v * w ≠ 0 →
62:     Int.gcd (Int.gcd u v) w = 1 → w223414 p u.natAbs → w223414 q v.natAbs → w223414 r w.natAbs →
63:     A * u + B * v = C * w →
64:     (max |(A : ℝ) * u| (max |(B : ℝ) * v| |(C : ℝ) * w|)) ^
65:         (1 - (1 + ε) * ((1 : ℝ) / p + 1 / q + 1 / r)) ≤ K * |(A : ℝ) * B * C| ^ (2 + ε)
66: 
67: def w511976 (K : ℝ) : Prop :=
68:   ∀ x y : ℕ, 0 < x → x < y → (∀ i ≤ 2, w856042 (x + i) = w856042 (y + i)) → (y : ℝ) ≤ K ^ 2
69: 
70: def w523671 (ε K : ℝ) : Prop :=
71:   ∀ n m : ℕ, Nat.factorial n + 1 = m ^ 2 → (m : ℝ) ≤ 2 * K * (4 : ℝ) ^ ((n : ℝ) * (1 + ε))
72: 
73: def w153163 (ε K : ℝ) : Prop :=
74:   ∀ (z r c : ℤ) (d n : ℕ), 1 ≤ d → z ≠ 0 → r ≠ 0 → c ≠ 0 → z ^ d + r = c * (Nat.factorial n : ℤ) →
75:     |(z : ℝ)| ^ d ≤ K * (|(z : ℝ)| * |(r : ℝ)| * |(c : ℝ)| * (4 : ℝ) ^ n) ^ (1 + ε)
76: 
77: def w742367 (ε K : ℝ) : Prop :=
78:   ∀ a n : ℕ, 2 ≤ a → 1 ≤ n →
79:     (((a ^ n - 1) / w804813 (a ^ n - 1) : ℕ) : ℝ) ≤ (K * (a : ℝ) ^ 2) ^ 2 * (a : ℝ) ^ (2 * ε * n)
80: 
[Output truncated. Continue reading with offset: 81]

**Tool: read**

**Input:**
```json
{
  "path": "Arithmetic/project-04/src/P/M39924.lean",
  "limit": 80
}
```

Read file Arithmetic/project-04/src/P/M39924.lean, lines 1-80
1: module
2: public import P.M94702
3: public import P.M25666
4: public import P.M35681
5: 
6: @[expose] public section
7: 
8: namespace w387988.v622112
9: 
10: open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
11: open scoped MatrixGroups Classical
12: 
13: def w472721 (B : ℕ → ℕ) : Prop :=
14:   ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → w182528 W →
15:     p.Prime → B (finrank ℚ F) < p → w763110 W p
16: 
17: def w873721 (B : ℕ → ℕ) : Prop :=
18:   ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (T : w316265 W) (m : ℕ),
19:     W.Δ ≠ 0 → w182528 W → finrank ℚ F ≤ m → (∀ σ, w465311 W σ T ∈ AddSubgroup.zmultiples T) →
20:       addOrderOf T ≤ B m
21: 
22: def w146552 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) : Prop :=
23:   W.Δ ≠ 0 ∧ w182528 W ∧ IntermediateField.adjoin ℚ {w420111 W} = ⊤ ∧ w158996 W p
24: 
25: def w418330 : Prop :=
26:   ∀ B, w873721 B → ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ),
27:     W.Δ ≠ 0 → w182528 W → p.Prime → 5 ≤ p → 2 * finrank ℚ F < p → B (60 * finrank ℚ F ^ 2) < p →
28:     ¬ w763110 W p → ∃ (K : Type) (_ : Field K) (_ : NumberField K) (V : WeierstrassCurve K),
29:       finrank ℚ K ≤ finrank ℚ F ∧ w146552 V p
30: 
31: def w129082 : Prop :=
32:   w293809 → w954536 → w912795 → w634010 → w418330
33: 
34: def w118550 : Prop :=
35:   ∀ (F : Type) [Field F] [NumberField F], log |(discr F : ℝ)| ≤
36:     finrank ℚ F * log (w856042 (discr F).natAbs) + (finrank ℚ F : ℝ) ^ 2 * log (finrank ℚ F)
37: 
38: def w296472 : Prop :=
39:   ∀ B, w873721 B → ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p d : ℕ),
40:     w146552 W p → p.Prime → finrank ℚ F ≤ d → 10 ^ 40 ≤ p → 6 * d < p → 1000 * B (60 * d ^ 2) < p →
41:       log (w856042 (discr F).natAbs) ≤ log (6 * p) + d * w280357 (w420111 W) + 2 * d ^ 2 * log p +
42:         10 ^ 33 * d ^ 6 * (ht (w420111 W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ)
43: 
44: def w208810 : Prop :=
45:   w418330 → w118550 → w296472 → w319051 → w249816 →
46:     w083005 (10 ^ 700) 120 →
47:     (∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 5 ≤ p →
48:       w158996 W p →
49:         ¬ w763110 W p ∧ w280357 (w420111 W) ≤ 2 / (p + 1) * ht (w420111 W) + 80) →
50:     ∀ A B : ℕ → ℕ, Monotone A → (∀ d, 10 ^ 30 * d ^ 7 ≤ A d ∧ w588642 d (1 / 6) (A d)) → w873721 B →
51:       w472721 fun d => 1000 * B (60 * d ^ 2) + A d ^ 600
52: 
53: variable {p : ℕ} [Fact p.Prime]
54: 
55: def w081896 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ₁ τ₂ : ℍ) : Prop :=
56:   ∀ X, w891620 X τ₁ τ₂ → w472901 ψ X → X.map ((↑) : ℤ → ZMod p) = 0
57: 
58: def w775361 (t : ZMod p) (R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ) : Prop :=
59:   ∀ ψ ψ' τ₁ τ₂, ψ.det = t → ψ'.det = t → w081896 ψ τ₁ τ₂ →
60:     analyticOrderAt (fun z => R ψ' τ₁ (ofComplex z)) τ₂ ≠ ⊤ ∧
61:       analyticOrderAt (fun z => R ψ τ₁ (ofComplex z)) τ₂ ≤ analyticOrderAt (fun z => R ψ' τ₁ (ofComplex z)) τ₂
62: 
63: def w600639 : Prop :=
64:   ∀ (p : ℕ) [Fact p.Prime] (t : ZMod p), 1000 ≤ p → t ≠ 0 →
65:     ∃ N A r b β n m R, w076961 t N A r b β n m R ∧ w775361 t R
66: 
67: def w227687 : Prop :=
68:   ∀ (L : Type) [Field L] [NumberField L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (τ : Fin 2 → ℍ)
69:     (j : Fin 2 → L) (ξ : Fin 2 → Fin 3 → (Fin 2 → ZMod p) → L) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p))
70:     (Z : Finset (HeightOneSpectrum (𝓞 L))) (g : HeightOneSpectrum (𝓞 L) → ℝ), 10 ^ 40 ≤ p →
71:     (∀ i, ι (j i) = w949631 (τ i) ∧ j i ≠ 0 ∧ j i ≠ 1728 ∧ ∀ k v, ι (ξ i k v) = w709496 k p v (τ i)) →
72:     j 0 ≠ j 1 → ψ.det ≠ 0 → w081896 ψ (τ 0) (τ 1) →
73:     (∀ w ∈ Z, w698702 w (6 * p : L) = 0 ∧ 0 ≤ w698702 w (j 0) ∧ 0 < g w ∧ g w ≤ w698702 w (j 0 - j 1) ∧
74:       (∀ c : L, c = 0 ∨ c = 1728 → 0 < w698702 w (j 0 - c) → g w ≤ w698702 w (j 0 - c)) ∧
75:       ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), S.det = 1 ∧ (S.adjugate * ψ).trace = 0 ∧
76:         ∀ k v, v ≠ 0 → w.valuation L (ξ 1 k (S.mulVec v) - ξ 0 k v) < 1) →
77:       (p : ℝ) ^ (1 / 4 : ℝ) / 4 * (∑ w ∈ Z, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤
78:         4 * 10 ^ 30 * (ht (j 0) + ht (j 1) + log p ^ 3)
79: 
80: def w220962 : Prop := w600639 → w227687
[Output truncated. Continue reading with offset: 81]

---

## Assistant

_Thinking:_

Summarizing analytic number theory and elliptic curve corollaries involving j-function, Eisenstein invariants, and SL2Z orbit properties.

_Thinking:_

Separating the corollary interface from modular Szpiro and abc-type inequality applications.

**Tool: shell**

**Input:**
```json
{
  "command": "python3 - << 'PY'\nimport sqlite3, collections\ncon=sqlite3.connect('index/repo.sqlite'); con.row_factory=sqlite3.Row\nprojs=[r[0] for r in con.execute(\"SELECT name FROM projects ORDER BY idx\")]\nprint(projs)\n# modules primary depth2 approx: use any canonical decl ns prefix; instead use files project sets per module from files table + declaring modules\n# simpler: distinct projects containing a module that defines under prefix (via files)\nfor root in ('w387988','w357961'):\n    print(f\"\\n== {root} depth2 by project (defining modules' projects via files) ==\")\n    prefixes={}\n    for ns, in con.execute(\"SELECT ns_path FROM namespaces_summary WHERE ns_path LIKE ? AND ns_path NOT LIKE '%.%.%.%'\", (root+'.%',)):\n        pass\n    # get depth2 list from summary\n    d2=[r[0] for r in con.execute(\"SELECT ns_path FROM namespaces_summary WHERE (ns_path=? OR ns_path LIKE ?) \", (root, root+'.%')) if r[0].count('.')==1]\n    for ns in sorted(d2, key=lambda x:-con.execute(\"SELECT variant_count FROM namespaces_summary WHERE ns_path=?\",(x,)).fetchone()[0])[:18]:\n        mods={r[0] for r in con.execute(\"SELECT DISTINCT defined_in_module FROM declarations WHERE enclosing_namespace=? OR enclosing_namespace LIKE ?\", (ns, ns+'.%'))}\n        pc=collections.Counter()\n        for m in mods:\n            for (p,) in con.execute(\"SELECT DISTINCT project FROM files WHERE module=?\", (m,)):\n                pc[p]+=1\n        print(ns, \"mods\", len(mods), dict(pc.most_common()))\nPY"
}
```

['project-01', 'project-02', 'project-03', 'project-04', 'project-05', 'project-06', 'project-07', 'project-08', 'project-09', 'project-10', 'project-11', 'project-12', 'project-13', 'project-zeros', 'project-zilber-pink']

== w387988 depth2 by project (defining modules' projects via files) ==
w387988.w430892 mods 527 {'project-02': 527, 'project-05': 527}
w387988.w897473 mods 213 {'project-08': 210, 'project-03': 209, 'project-07': 205, 'project-12': 15, 'project-04': 13, 'project-05': 7}
w387988.v622112 mods 147 {'project-04': 147}
w387988.w607049 mods 135 {'project-02': 135, 'project-05': 135}
w387988.w875162 mods 118 {'project-04': 118, 'project-08': 118}
w387988.w206840 mods 93 {'project-05': 93}
w387988.w898504 mods 85 {'project-03': 85}
w387988.w007212 mods 80 {'project-10': 80}
w387988.w623502 mods 62 {'project-03': 62, 'project-08': 62}
w387988.w703637 mods 53 {'project-05': 53}
w387988.Integral mods 51 {'project-03': 51, 'project-07': 51, 'project-08': 51}
w387988.w304991 mods 33 {'project-10': 33}
w387988.w530595 mods 31 {'project-07': 31, 'project-12': 3}
w387988.w593100 mods 23 {'project-04': 23, 'project-08': 23}
w387988.v752461 mods 19 {'project-06': 19}
w387988.w514921 mods 13 {'project-05': 13, 'project-07': 1, 'project-12': 1}
w387988.w902596 mods 11 {'project-05': 11}
w387988.w533159 mods 9 {'project-05': 9}

== w357961 depth2 by project (defining modules' projects via files) ==
w357961.w534253 mods 151 {'project-zilber-pink': 151}
w357961.w080701 mods 528 {'project-01': 528, 'project-02': 528, 'project-03': 528, 'project-04': 528, 'project-05': 528, 'project-06': 528, 'project-07': 528, 'project-08': 528, 'project-10': 528, 'project-zilber-pink': 528, 'project-09': 490, 'project-12': 490, 'project-11': 478, 'project-13': 478, 'project-zeros': 459}
w357961.v174784 mods 278 {'project-01': 278, 'project-02': 278, 'project-03': 278, 'project-04': 278, 'project-05': 278, 'project-06': 278, 'project-07': 278, 'project-08': 278, 'project-09': 278, 'project-10': 278, 'project-11': 278, 'project-12': 278, 'project-13': 278, 'project-zeros': 278, 'project-zilber-pink': 278}
w357961.w560388 mods 227 {'project-zilber-pink': 227, 'project-01': 212, 'project-02': 212, 'project-03': 212, 'project-04': 212, 'project-05': 212, 'project-06': 212, 'project-07': 212, 'project-08': 212, 'project-09': 212, 'project-10': 212, 'project-12': 212, 'project-13': 212, 'project-11': 209, 'project-zeros': 100}
w357961.v810778 mods 221 {'project-01': 221, 'project-02': 221, 'project-03': 221, 'project-04': 221, 'project-05': 221, 'project-06': 221, 'project-07': 221, 'project-08': 221, 'project-09': 221, 'project-10': 221, 'project-11': 221, 'project-12': 221, 'project-13': 221, 'project-zeros': 221, 'project-zilber-pink': 221}
w357961.w075803 mods 140 {'project-zilber-pink': 140, 'project-01': 138, 'project-02': 138, 'project-03': 138, 'project-04': 138, 'project-05': 138, 'project-06': 138, 'project-07': 138, 'project-08': 138, 'project-09': 138, 'project-10': 138, 'project-12': 138, 'project-13': 138, 'project-11': 101, 'project-zeros': 27}
w357961.w904492 mods 104 {'project-01': 104, 'project-02': 104, 'project-03': 104, 'project-04': 104, 'project-05': 104, 'project-06': 104, 'project-07': 104, 'project-08': 104, 'project-09': 104, 'project-10': 104, 'project-11': 104, 'project-12': 104, 'project-13': 104, 'project-zeros': 104, 'project-zilber-pink': 104}
w357961.w560912 mods 57 {'project-01': 57, 'project-02': 57, 'project-03': 57, 'project-04': 57, 'project-05': 57, 'project-06': 57, 'project-07': 57, 'project-08': 57, 'project-09': 57, 'project-10': 57, 'project-11': 57, 'project-12': 57, 'project-13': 57, 'project-zilber-pink': 57, 'project-zeros': 56}
w357961.w322504 mods 32 {'project-zeros': 32, 'project-zilber-pink': 32, 'project-01': 31, 'project-02': 31, 'project-03': 31, 'project-04': 31, 'project-05': 31, 'project-06': 31, 'project-07': 31, 'project-08': 31, 'project-09': 31, 'project-10': 31, 'project-11': 31, 'project-12': 31, 'project-13': 31}
w357961.v747052 mods 25 {'project-01': 25, 'project-02': 25, 'project-03': 25, 'project-04': 25, 'project-05': 25, 'project-06': 25, 'project-07': 25, 'project-08': 25, 'project-09': 25, 'project-10': 25, 'project-11': 25, 'project-12': 25, 'project-13': 25, 'project-zeros': 25, 'project-zilber-pink': 25}
w357961.v746865 mods 23 {'project-01': 23, 'project-02': 23, 'project-03': 23, 'project-04': 23, 'project-05': 23, 'project-06': 23, 'project-07': 23, 'project-08': 23, 'project-09': 23, 'project-10': 23, 'project-11': 23, 'project-12': 23, 'project-13': 23, 'project-zeros': 23, 'project-zilber-pink': 23}
w357961.v622112 mods 19 {'project-01': 19, 'project-02': 19, 'project-03': 19, 'project-04': 19, 'project-05': 19, 'project-06': 19, 'project-07': 19, 'project-08': 19, 'project-09': 19, 'project-10': 19, 'project-12': 19, 'project-13': 19, 'project-zilber-pink': 19, 'project-11': 15, 'project-zeros': 15}
w357961.v767560 mods 19 {'project-01': 19, 'project-02': 19, 'project-03': 19, 'project-04': 19, 'project-05': 19, 'project-06': 19, 'project-07': 19, 'project-08': 19, 'project-09': 19, 'project-10': 19, 'project-12': 19, 'project-13': 19, 'project-zilber-pink': 19, 'project-11': 18, 'project-zeros': 18}
w357961.w080086 mods 18 {'project-01': 18, 'project-02': 18, 'project-03': 18, 'project-04': 18, 'project-05': 18, 'project-06': 18, 'project-07': 18, 'project-08': 18, 'project-09': 18, 'project-10': 18, 'project-11': 18, 'project-12': 18, 'project-13': 18, 'project-zeros': 18, 'project-zilber-pink': 18}
w357961.v816579 mods 16 {'project-01': 16, 'project-02': 16, 'project-03': 16, 'project-04': 16, 'project-05': 16, 'project-06': 16, 'project-07': 16, 'project-08': 16, 'project-09': 16, 'project-10': 16, 'project-11': 16, 'project-12': 16, 'project-13': 16, 'project-zeros': 16, 'project-zilber-pink': 16}
w357961.v556251 mods 15 {'project-01': 15, 'project-02': 15, 'project-03': 15, 'project-04': 15, 'project-05': 15, 'project-06': 15, 'project-07': 15, 'project-08': 15, 'project-09': 15, 'project-10': 15, 'project-11': 15, 'project-12': 15, 'project-13': 15, 'project-zeros': 15, 'project-zilber-pink': 15}
w357961.w903466 mods 13 {'project-01': 13, 'project-02': 13, 'project-03': 13, 'project-04': 13, 'project-05': 13, 'project-06': 13, 'project-07': 13, 'project-08': 13, 'project-09': 13, 'project-10': 13, 'project-11': 13, 'project-12': 13, 'project-13': 13, 'project-zeros': 13, 'project-zilber-pink': 13}
w357961.v887503 mods 9 {'project-01': 9, 'project-02': 9, 'project-03': 9, 'project-04': 9, 'project-05': 9, 'project-06': 9, 'project-07': 9, 'project-08': 9, 'project-09': 9, 'project-10': 9, 'project-11': 9, 'project-12': 9, 'project-13': 9, 'project-zeros': 9, 'project-zilber-pink': 9}


---

## Assistant

_Thinking:_



**Tool: shell**

**Input:**
```json
{
  "command": "grep -n \"^namespace\\|^open\\|public import\" Arithmetic/project-zilber-pink/src/P/M80103.lean | head -20; echo ---; ls Arithmetic/project-01/src/P/M80103.lean 2>&1; grep -rn \"w534253\" Arithmetic/project-zilber-pink/src/P/M80103.lean | head; echo ---; head -30 Arithmetic/project-zilber-pink/src/P/M80103.lean"
}
```

3:public import P.M20343
4:public import P.M02210
6:namespace w357961.w534253.w357961.w080701
10:namespace w357961.w534253.w357961.w080701.Span
13:namespace w357961.w534253
15:open w357961.w534253
19:open scoped NNReal BigOperators
21:namespace w357961.w534253.w357961.w080701.w695525
22:open _root_.w357961 _root_.w357961.w080701
23:open w903466
---
ls: Arithmetic/project-01/src/P/M80103.lean: No such file or directory
Arithmetic/project-zilber-pink/src/P/M80103.lean:6:namespace w357961.w534253.w357961.w080701
Arithmetic/project-zilber-pink/src/P/M80103.lean:9:end w357961.w534253.w357961.w080701
Arithmetic/project-zilber-pink/src/P/M80103.lean:10:namespace w357961.w534253.w357961.w080701.Span
Arithmetic/project-zilber-pink/src/P/M80103.lean:12:end w357961.w534253.w357961.w080701.Span
Arithmetic/project-zilber-pink/src/P/M80103.lean:13:namespace w357961.w534253
Arithmetic/project-zilber-pink/src/P/M80103.lean:14:end w357961.w534253
Arithmetic/project-zilber-pink/src/P/M80103.lean:15:open w357961.w534253
Arithmetic/project-zilber-pink/src/P/M80103.lean:21:namespace w357961.w534253.w357961.w080701.w695525
Arithmetic/project-zilber-pink/src/P/M80103.lean:189:end w357961.w534253.w357961.w080701.w695525
---
module

public import P.M20343
public import P.M02210

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w941028 w112637 Span w728385 w405072 v171196)
export _root_.w357961.w080701 (w024786)
end w357961.w534253.w357961.w080701
namespace w357961.w534253.w357961.w080701.Span
export _root_.w357961.w080701.Span (w381257)
end w357961.w534253.w357961.w080701.Span
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701.w695525
open _root_.w357961 _root_.w357961.w080701
open w903466
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

inductive v893965 (T : ∀ l : Λ, v501792 D n η l) (E : w131897 → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | w324956 (l : Λ) {j : ℕ} (hj : j ≤ n) : v893965 T E ((T l).G j E) (w901719 D n (w108402 η l j) E)
  | w433116 : v893965 T E (w647302 D n η Λ E) (w647302 D n η Λ E)
  | top : v893965 T E (w851296 W E) (w851296 W E)
def v439092 (T : ∀ l : Λ, v501792 D n η l) (E : w131897 → ZMod (p ^ n)) : Set W.M.F :=


---

## Assistant

_Thinking:_

Identifying a re-export shim namespace and recommending excluding it from naming while documenting it as CoreZilberShim with low confidence.

Confirmed: `w534253` in project-zilber-pink is just a re-export shim wrapping the real core namespace. Sampling the remaining clusters (v174784, w904492, w875162, w206840…) to finish identification.

**Tool: read**

**Input:**
```json
{
  "path": "Arithmetic/project-01/src/P/M84136.lean",
  "limit": 130
}
```

Read file Arithmetic/project-01/src/P/M84136.lean, lines 1-130
1: module
2: 
3: public import P.M84332
4: 
5: @[expose] public section
6: 
7: open Finset Filter Topology
8: open scoped NNReal ENNReal
9: noncomputable section
10: namespace w357961.v174784
11: 
12: structure w141786 (C R : Type) [Preorder C] [Preorder R] where
13:   N : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], (κ → R) → (ι → C) → Matrix κ ι ℚ → ℝ≥0
14:   zero : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C), N b a 0 = 0
15:   col : ∀ {ι ι' κ} [Fintype ι] [Fintype ι'] [Fintype κ] (b : κ → R) (a : ι → C) (a' : ι' → C)
16:     (t : Matrix κ ι ℚ) (q : Matrix ι ι' ℚ), (∀ i i', q i i' ≠ 0 → a' i' ≤ a i) → N b a' (t * q) ≤ N b a t
17:   row : ∀ {ι κ κ'} [Fintype ι] [Fintype κ] [Fintype κ'] (b : κ → R) (b' : κ' → R) (a : ι → C)
18:     (t : Matrix κ ι ℚ) (p : Matrix κ' κ ℚ), (∀ k' k, p k' k ≠ 0 → b k ≤ b' k') → N b' a (p * t) ≤ N b a t
19:   block : ∀ {ι ι' κ κ'} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (b : κ → R) (b' : κ' → R)
20:     (a : ι → C) (a' : ι' → C) (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) (w : Matrix κ ι' ℚ),
21:     N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t 0 0 t') = N b a t + N b' a' t' ∧
22:     N b a t + N b' a' t' ≤ N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t w 0 t')
23: 
24: @[ext] structure Tag (C : Type) where
25:   c : C
26:   h : ℝ
27: 
28: instance (C : Type) : Preorder (Tag C) where
29:   le a b := a.c = b.c ∧ a.h ≤ b.h
30:   le_refl _ := ⟨rfl, le_rfl⟩
31:   le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
32: 
33: def Tag.up {C : Type} (c : ℝ) (a : Tag C) : Tag C := ⟨a.c, a.h + c⟩
34: def Tag.v480196 {C : Type} (a : Tag C) : Tag C := ⟨a.c, -a.h⟩
35: def Tag.map {C C' : Type} (f : C → C') (a : Tag C) : Tag C' := ⟨f a.c, a.h⟩
36: def Tag.mul {C C' : Type} (a : Tag C) (a' : Tag C') : Tag (C × C') := ⟨(a.c, a'.c), a.h + a'.h⟩
37: 
38: abbrev w879198 (C R : Type) : Type 1 := w141786 (Tag C) (Tag R)
39: 
40: namespace w141786
41: variable {C R C' R' : Type}
42: 
43: def pull [Preorder C] [Preorder R] [Preorder C'] [Preorder R'] (r : w141786 C R) (f : C' →o C) (g : R' →o R) :
44:     w141786 C' R' where
45:   N b a := r.N (g ∘ b) (f ∘ a)
46:   zero _ _ := r.zero _ _
47:   col _ _ _ t q h := r.col _ _ _ t q fun i i' e => f.mono (h i i' e)
48:   row _ _ _ t p h := r.row _ _ _ t p fun k k' e => g.mono (h k k' e)
49:   block b b' a a' t t' w := by
50:     rw [Sum.comp_elim, Sum.comp_elim]; exact r.block _ _ _ _ t t' w
51: 
52: def v122109 [Preorder C] [Preorder R] (r : w141786 C R) (b : R) (a : C) : ℝ :=
53:   r.N (fun _ : Unit => b) (fun _ : Unit => a) 1
54: 
55: def v832052 [Preorder C] [Preorder R] (r : w141786 C R) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) :
56:     ℝ := r.N b a fun _ _ => 1
57: 
58: private theorem v127563 [Preorder C] [Preorder R] (r : w141786 C R) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι']
59:     [Fintype κ] [Fintype κ'] (b : κ → R) (b' : κ' → R) (a : ι → C) (a' : ι' → C) (t : Matrix κ ι ℚ)
60:     (t' : Matrix κ' ι' ℚ) (w : Matrix κ' ι ℚ) :
61:     r.N (Sum.elim b' b) (Sum.elim a' a) (Matrix.fromBlocks t' w 0 t) ≤
62:       r.N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t 0 w t') := by
63:   classical
64:   have e : Matrix.fromBlocks t' w 0 t =
65:       (Matrix.fromBlocks 0 1 1 0 : Matrix (κ' ⊕ κ) (κ ⊕ κ') ℚ) *
66:         (Matrix.fromBlocks t 0 w t' * (Matrix.fromBlocks 0 1 1 0 : Matrix (ι ⊕ ι') (ι' ⊕ ι) ℚ)) := by
67:     simp [Matrix.fromBlocks_multiply]
68:   rw [e]
69:   refine (r.row (Sum.elim b b') _ _ _ _ ?_).trans (r.col _ _ _ _ _ ?_)
70:   · rintro (k | k) (k' | k') h <;> simp_all [Matrix.one_apply]
71:   · rintro (k | k) (k' | k') h <;> simp_all [Matrix.one_apply]
72: 
73: private theorem v985684 {a b : Tag C} (h : a ≤ b) : b.v480196 ≤ a.v480196 := ⟨h.1.symm, _root_.neg_le_neg h.2⟩
74: 
75: theorem w222370 (r : w879198 C R) : ∃ r' : w879198 R C, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag C)
76:     (a : ι → Tag R) (m : Matrix κ ι ℚ), r'.N b a m = r.N (Tag.v480196 ∘ a) (Tag.v480196 ∘ b) m.transpose := by
77:   refine ⟨{ N b a m := r.N (Tag.v480196 ∘ a) (Tag.v480196 ∘ b) m.transpose
78:             zero _ _ := r.zero _ _
79:             col b a a' t q h := ?_
80:             row b b' a t p h := ?_
81:             block b b' a a' t t' w := ?_ }, fun _ _ _ => rfl⟩
82:   · rw [Matrix.transpose_mul]
83:     exact r.row _ _ _ _ _ fun i' i e => v985684 (h i i' e)
84:   · rw [Matrix.transpose_mul]
85:     exact r.col _ _ _ _ _ fun k k' e => v985684 (h k' k e)
86:   · simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Sum.comp_elim]
87:     refine ⟨(r.block _ _ _ _ _ _ 0).1, ?_⟩
88:     rw [add_comm]
89:     exact (r.block _ _ _ _ _ _ w.transpose).2.trans (r.v127563 _ _ _ _ _ _ _)
90: 
91: def v388146 (r : w879198 C R) : w879198 R C := r.w222370.choose
92: 
93: theorem w703749 (r : w879198 C R) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag C) (a : ι → Tag R)
94:     (m : Matrix κ ι ℚ) : r.v388146.N b a m = r.N (Tag.v480196 ∘ a) (Tag.v480196 ∘ b) m.transpose :=
95:   r.w222370.choose_spec b a m
96: 
97: structure w633124 (r : w879198 C R) : Prop where
98:   col : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (c : ℝ),
99:     (r.N b (Tag.up c ∘ a) m : ℝ) = Real.exp c * r.N b a m
100:   row : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (c : ℝ),
101:     (r.N (Tag.up c ∘ b) a m : ℝ) = Real.exp (-c) * r.N b a m
102: 
103: def w170130 (r : w879198 C R) (u u₀ : C) : Prop :=
104:   ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ (Option ι) ℚ) (h : ℝ),
105:     r.N b (fun o => o.elim ⟨u, h⟩ a) m ≤ r.N b (fun o => o.elim ⟨u₀, h⟩ a) m
106: 
107: def w173425 (r : w879198 C R) (τ t₀ : R) : Prop :=
108:   ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix (Option κ) ι ℚ) (h : ℝ),
109:     r.N (fun o => o.elim ⟨τ, h⟩ b) a m ≤ r.N (fun o => o.elim ⟨t₀, h⟩ b) a m
110: 
111: end w141786
112: 
113: section w087910
114: variable {M : v747052.{0} ℚ} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
115: def w270753 (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) : M.Sub μ := univ.sup fun i => v747052.Sub.v345744 (fun m => q m i) (U i)
116: def w581994 (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : M.Sub μ := univ.inf fun k => (K k).v663963 fun _ m => p k m
117: end w087910
118: 
119: structure w256928 {C R : Type} [Preorder C] [Preorder R] (r : w141786 C R) where
120:   M : w961244.{0} ℚ
121:   U : C → M.tov747052.Sub Unit
122:   K : R → M.tov747052.Sub Unit
123:   w994005 : Monotone U
124:   w438100 : Monotone K
125:   rel_eq : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : ι → C) (b : κ → R)
126:     (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ), M.rel (w270753 q (U ∘ a)) (w581994 p (K ∘ b)) = r.N b a (p * q)
127: 
128: namespace w256928
129: variable {C R C' R' : Type} [Preorder C] [Preorder R] [Preorder C'] [Preorder R'] {r r' : w141786 C R}
130: 
[Output truncated. Continue reading with offset: 131]

**Tool: read**

**Input:**
```json
{
  "path": "Arithmetic/project-01/src/P/M07097.lean",
  "limit": 80
}
```

Read file Arithmetic/project-01/src/P/M07097.lean, lines 1-80
1: module
2: 
3: public import P.M49581
4: public import P.M74262
5: import P.M76341
6: import P.M88110
7: import P.M64247
8: import P.M77897
9: 
10: @[expose] public section
11: 
12: open MeasureTheory Filter Topology Polynomial
13: open scoped NNReal ENNReal BigOperators
14: noncomputable section
15: namespace w357961
16: open w903466 v767560
17: namespace w904492
18: variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {k : ℕ}
19: 
20: set_option linter.unusedSectionVars false in
21: theorem w979658 {N : w322504.{0} K} (d : w322504.w976979 M N) (D : v999155 M k) (D' : v999155 N k) (hg : D'.g = D.g)
22:     (hR : D'.R = D.R) (hz : ∀ v, D'.z v = d.w392085 (D.z v)) (e : ℕ) : d.w779923 _ (D.w915440 e) ≤ D'.w915440 e := by
23:   refine le_iInf (α := N.Sub _) fun v => ((d.w779923 _).mono (iInf_le (α := M.Sub _) _ v)).trans ?_
24:   have unit : IsUnit (w741098 (D.g v) e).det := (w879700 (D.det v) e).isUnit
25:   rw [d.w533253 (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), hg, hR, hz]
26:   exact v747052.Sub.v146988 _ (le_iInf (α := N.Sub _) fun j =>
27:     ((d.w779923 _).mono (iInf_le (α := M.Sub _) _ j)).trans (d.le_comap _ _))
28: namespace v999155
29: variable (D : v999155 M k)
30: theorem w567093 (p : K × K) (a : ℝ) : (D.v565840.v892529 p).step a = (D.w629235 (D.v498322 a)).v892529 p := rfl
31: private theorem w647229 (p : K × K) (j : ℕ) : (D.v565840.v892529 p).step (D.w492462 - j) = (D.w629235 (j + 1)).v892529 p := by
32:   rw [w567093, w043232.w533011]
33: theorem w775319 {p : K × K} (hp : D.w932892 p) : D.v565840.v892529 p = D.v892529 p :=
34:   w560912.ext (funext fun a => by rw [w567093, D.w203641 _ hp, D.w542641 hp])
35: set_option linter.unusedVariables false in
36: theorem w093978 {p : K × K} (hp : p ≠ 0) : w327685 (D.v565840.v892529 p) D.w492462 := by
37:   refine ⟨fun a => ?_, ?_, ?_⟩
38:   · simp only [w567093, v498322, Int.ceil_intCast]
39:   · have := D.w647229 p (2 * D.w492462)
40:     rwa [w043232.w759288 D (Nat.lt_succ_self _), w657597.w166962,
41:       show (D.w492462 - (2 * D.w492462 : ℕ) : ℝ) = -D.w492462 by push_cast; ring] at this
42:   · have : D.v498322 (D.w492462 + 1) = 0 := by
43:       rw [v498322, Int.ceil_add_one, Int.ceil_natCast]
44:       omega
45:     rw [w567093, this, w043232.w155779, w657597.w166962]
46: theorem w933723 {p : K × K} (hp : p ≠ 0) (e : ℕ) :
47:     w322504.w553964 (D.w915440 e) = ∑ j ∈ Finset.range e, w322504.w553964 ((D.v565840.v892529 p).step (D.w492462 - j)) := by
48:   have w028214 : ∀ j, D.w687699 (j + 1) = w322504.w553964 (D.w915440 (j + 1)) - w322504.w553964 (D.w915440 j) := fun _ => rfl
49:   simp only [w647229, w657597.w453610 _ hp, w541162, w028214]
50:   rw [Finset.sum_range_sub fun e => w322504.w553964 (D.w915440 e), w151658.w207618, sub_zero]
51: theorem w818702 {p : K × K} (hp : p ≠ 0) : (D.v565840.v892529 p).v463997 = ∑ v, (D.z v).v463997 := by
52:   have hermite := D.w872725 0
53:   rw [zero_add, D.w933723 hp, ← (D.w093978 hp).w499633, Finset.sum_add_distrib, ← Finset.sum_mul,
54:     ← Nat.cast_sum, Nat.cast_zero, zero_mul, zero_add] at hermite
55:   exact add_right_cancel hermite
56: theorem w584842 {p : K × K} (hp : p ≠ 0) : ∑ e ∈ Finset.range (2 * D.w492462), w322504.w553964 (D.w915440 (e + 1)) =
57:     (w225675 (D.v565840.v892529 p) ^ 2 + (2 * D.w492462 + 1) * ∑ v, (D.z v).v463997 + D.w492462 * (D.w492462 + 1) * M.v296260) / 2 := by
58:   have first := (D.w093978 hp).w499633
59:   have split : 2 * ∑ j ∈ Finset.range (2 * D.w492462), ((2 * D.w492462 : ℕ) - j : ℝ) * w322504.w553964 ((D.v565840.v892529 p).step (D.w492462 - j)) =
60:       ∑ j ∈ Finset.range (2 * D.w492462), (2 * (D.w492462 - j : ℝ) - 1) * w322504.w553964 ((D.v565840.v892529 p).step (D.w492462 - j)) +
61:         (2 * D.w492462 + 1) * ∑ j ∈ Finset.range (2 * D.w492462), w322504.w553964 ((D.v565840.v892529 p).step (D.w492462 - j)) := by
62:     rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
63:     exact Finset.sum_congr rfl fun j _ => by push_cast; ring
64:   simp only [D.w933723 hp, w043232.w184628]
65:   rw [(D.w093978 hp).w803044, ← D.w818702 hp]
66:   linear_combination split / 2 - (2 * D.w492462 + 1) / 2 * first
67: set_option linter.unusedSectionVars false in
68: theorem w399266 {𝔟 : w657597 M} (h : 𝔟.w015542) : Tendsto
69:     (fun e : ℕ => w322504.w553964 (M := M) (𝔟.b e ⊓ D.w915440 e) - (e - D.w492462) * 𝔟.v857391) atTop (𝓝 (D.w850399 𝔟)) := by
70:   have w515110 := 𝔟.w363276 D.g D.det D.w560302 (fun v => 2 * D.R v) fun v => w022620 (D.z v) (D.R v)
71:   have lim := (w515110.sub h.v840176).sub_const (D.w492462 * 𝔟.v857391)
72:   rw [← tendsto_add_atTop_iff_nat (∑ v, 2 * D.R v)]
73:   convert lim using 2 with e
74:   · rw [w086221, ← Finset.mul_sum, w492462]
75:     push_cast
76:     ring
77:   · simp only [w850399, w657597.w625229, w492462, Finset.sum_sub_distrib, ← Finset.sum_mul, Nat.cast_sum]
78:     ring
79: theorem w597048 {𝔟 : w657597 M} (h : 𝔟.w015542) {p : K × K} (hp : p ≠ 0) :
80:     D.w850399 𝔟 ≤ w530770 (w560912.v777704 (𝔟.v892529 p)) (D.v565840.v892529 p) := by
[Output truncated. Continue reading with offset: 81]

**Tool: read**

**Input:**
```json
{
  "path": "Arithmetic/project-01/src/P/M78089.lean",
  "limit": 80
}
```

Read file Arithmetic/project-01/src/P/M78089.lean, lines 1-80
1: module
2: 
3: public import P.M33392
4: import P.M46035
5: import P.M87063
6: import P.M26432
7: 
8: @[expose] public section
9: 
10: open MeasureTheory Filter Topology
11: open scoped NNReal ENNReal BigOperators
12: noncomputable section
13: namespace w357961
14: open w903466 v767560
15: namespace v746865
16: variable {A : v746865} {ι κ : Type} [Fintype ι] [Fintype κ]
17: 
18: theorem w558743 (A : v746865) : (⊤ : A.M.Sub Unit) ∈ A.v160903 := A.tow058570.w558743
19: theorem w440099 (A : v746865) : (⊥ : A.M.Sub Unit) ∈ A.v160903 := A.tow058570.w440099
20: theorem w819018 {U : A.M.Sub Unit} (h : U ∈ A.v160903) : A.v968609 U := v747052.v968609.gen h
21: theorem w870049 : A.v968609 (⊥ : A.M.Sub ι) := v747052.v968609.bot ι
22: theorem w515103 : A.v968609 (⊤ : A.M.Sub ι) := v747052.v968609.top ι
23: theorem w067405 {S S' : A.M.Sub ι} (h : A.v968609 S) (h' : A.v968609 S') : A.v968609 (S ⊓ S') := v747052.v968609.inf h h'
24: theorem w842092 {S S' : A.M.Sub ι} (h : A.v968609 S) (h' : A.v968609 S') : A.v968609 (S ⊔ S') := v747052.v968609.sup h h'
25: theorem w807091 (t : Matrix κ ι ℚ) {S : A.M.Sub ι} (h : A.v968609 S) : A.v968609 (S.map t : A.M.Sub κ) := v747052.v968609.map t h
26: theorem w258868 (t : Matrix κ ι ℚ) {S : A.M.Sub κ} (h : A.v968609 S) : A.v968609 (S.v663963 t : A.M.Sub ι) :=
27:   v747052.v968609.comap t h
28: theorem w943417 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.v968609 S) : A.v968609 (v569334 t S) :=
29:   w067405 h (w258868 _ w870049)
30: theorem w999643 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : A.v968609 S) (h' : A.v968609 S') : A.v968609 (w550236 S S') :=
31:   v747052.v968609.w530411 h h'
32: theorem w929122 {J : Type} [Fintype J] {S : J → A.M.Sub ι} (h : ∀ j, A.v968609 (S j)) :
33:     A.v968609 (v747052.Sub.v361912 S : A.M.Sub (ι × J)) := v747052.v968609.v361912 h
34: theorem w259242 {J : Type} [Finite J] {S : J → A.M.Sub ι} (h : ∀ j, A.v968609 (S j)) : A.v968609 (⨅ j, S j) :=
35:   w322504.w297200 (Set.finite_range _) (Set.forall_mem_range.2 h)
36: theorem w739496 {U : ι → A.M.Sub Unit} (h : ∀ j, A.v968609 (U j)) : A.v968609 (w904492.w264436 U) :=
37:   w259242 fun j => w258868 _ (h j)
38: theorem w450670 (g : w354531 v642603) {S : A.M.Sub ι} (h : A.v968609 S) : A.v968609 ((A.act.hom g).app ι S) := h.v089970 g
39: 
40: theorem w977894 {P : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop}
41:     (step : ∀ U ∈ A.v160903, P Unit U)
42:     (hsum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ), A.v968609 S → A.v968609 S' →
43:       P ι S → P κ S' → P (ι ⊕ κ) (w550236 S S'))
44:     (w063764 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι), A.v968609 S → P ι S → P κ (v639631 e S))
45:     (w102701 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι), A.v968609 S →
46:       Function.Injective g.mulVec → P ι S → P κ (w373349 g S))
47:     (w469651 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub (ι ⊕ κ)), A.v968609 S → P (ι ⊕ κ) S →
48:       P κ (flat S) ∧ P ι (w771921 S))
49:     {S : A.M.Sub ι} (h : A.v968609 S) : P ι S := by
50:   have closed : w940222 fun ι _ (S : A.M.Sub ι) => A.v968609 S ∧ P ι S :=
51:     { top := ⟨w515103, step ⊤ A.w558743⟩
52:       sum := fun h h' => ⟨w999643 h.1 h'.1, hsum _ _ h.1 h'.1 h.2 h'.2⟩
53:       perm := fun e _ h => ⟨w807091 _ h.1, w063764 e _ h.1 h.2⟩
54:       w373349 := fun g _ hg h => ⟨w807091 _ h.1, w102701 g _ h.1 hg h.2⟩
55:       flat := fun h => ⟨w258868 _ h.1, (w469651 _ h.1 h.2).1⟩
56:       w771921 := fun h => ⟨w807091 _ h.1, (w469651 _ h.1 h.2).2⟩ }
57:   exact (closed.v526259 (fun U hU => ⟨w819018 hU, step U hU⟩) h).2
58: 
59: variable {y z : A.M.F}
60: theorem w152852.v850030 {s : Set (A.M.Sub Unit)} (fin : s.Finite) (hs : ∀ S ∈ s, A.v968609 S)
61:     (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ y.step a ∈ s) : A.w152852 y := by
62:   refine ⟨((fin.insert ⊥).insert ⊤).subset (Set.range_subset_iff.2 h), fun a => ?_⟩
63:   rcases h a with e | e | e
64:   exacts [e ▸ w515103, e ▸ w870049, hs _ e]
65: theorem w152852.w432564 (hz : A.w152852 z) (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, z.step b = y.step a) :
66:     A.w152852 y :=
67:   w152852.v850030 hz.1 (Set.forall_mem_range.2 hz.2) h
68: theorem w152852.v665726 : A.w152852 0 :=
69:   w152852.v850030 Set.finite_empty (by simp) fun a => by rw [w560912.w767154]; split_ifs <;> simp
70: theorem w152852.v777704 {S : A.M.Sub Unit} (h : A.v968609 S) : A.w152852 (w560912.v777704 S) :=
71:   w152852.v850030 (Set.finite_singleton S) (by simpa using h) fun a => by rw [w560912.w340612]; split_ifs <;> simp
72: theorem w152852.smul (h : A.w152852 y) (ξ : ℝ≥0) : A.w152852 (ξ • y) := by
73:   rcases eq_or_ne ξ 0 with rfl | hξ
74:   · rw [w903466.zero_smul']; exact w152852.v665726
75:   · exact h.w432564 fun a => .inr (.inr ⟨_, (w560912.w927538 hξ y a).symm⟩)
76: theorem w152852.v933416 (h : A.w152852 y) (c : ℝ) : A.w152852 (y.v933416 c) :=
77:   h.w432564 fun _ => .inr (.inr ⟨_, rfl⟩)
78: theorem w152852.v311397 (h : A.w152852 y) (a : ℝ≥0) : A.w152852 (y.v311397 a) :=
79:   h.w432564 fun b => by rw [w560912.w664324]; split_ifs <;> simp
80: theorem w152852.v189190 (h : A.w152852 y) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) : A.w152852 (y.v189190 δ θ hδ) :=
[Output truncated. Continue reading with offset: 81]

---

## Assistant

_Thinking:_

Analyzing an abstract matrix rank functional with monotonicity, homogeneity, and lattice representation plus asymptotic limit theorems.

**Tool: shell**

**Input:**
```json
{
  "command": "for f in \"Arithmetic/project-01/src/P/M10717.lean\" \"Arithmetic/project-05/src/P/M62941.lean\" \"Arithmetic/project-05/src/P/M76318.lean\" \"Arithmetic/project-03/src/P/M99718.lean\" \"Arithmetic/project-03/src/P/M88671.lean\"; do echo \"===== $f\"; head -45 \"$f\"; done"
}
```

===== Arithmetic/project-01/src/P/M10717.lean
head: Arithmetic/project-01/src/P/M10717.lean: No such file or directory
===== Arithmetic/project-05/src/P/M62941.lean
module
public import P.M77528
public import P.M41487
public import P.M35514

@[expose] public section

noncomputable section

namespace w387988.w206840

open NumberField IsDedekindDomain Module Polynomial w351061 w439130.V.w618655 w533159

def w750752 (Γ : Set ℂ) : Prop :=
  (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ Γ = w900622 a b c) ∨
    ∃ (c : ℂ) (r : ℝ), 0 < r ∧ Γ = Metric.sphere c r

def w998668 (b : ℕ) (S : Set ℂ) (p : Fin 20 → ℂ) : Prop :=
  w166672 b S p ∨ ∃ Γ, w750752 Γ ∧ (∃ e : Fin 3 ↪ Fin 20, ∀ k, p (e k) ∈ Γ) ∧
    w166672 b (S \ Γ) p

def w689432 {K : Type} [Field K] (α β γ δ z w : K) : K := α * (z * w) + β * z + γ * w + δ

def w583034 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (f : ℚ[X]), f.Separable → f.natDegree = 6 → (∀ k, w684569 g (f.coeff k)) →
    ∀ x y : ℚ, f.eval x = y ^ 2 → w684569 (G g) x

def w745541 : Prop :=
  ∀ G G', Lift G G' → w133961 → w379277 → w615954 G → w583034 G'

def w769024 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ), w209991 S → 0 ∈ S → 1 ∈ S → ∀ w : Fin 5 → ℂ,
    Function.Injective w → (∀ j, w j ∈ S ∧ (w j).im ≠ 0 ∧ w024773 g (w j) 0 ∧
      w024773 g (w j) 1) → ∀ z ∈ S, z.im = 0 → w024773 (G g) z 0 ∧ w024773 (G g) z 1

def w521176 : Prop := ∀ G G', Lift G G' → w583034 G → w769024 G'

def w154865 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (u₀ u₁ z o : ℂ), u₀ ≠ u₁ → w024773 g u₀ u₁ → w024773 g z u₀ →
    w024773 g z u₁ → w024773 g o u₀ → w024773 g o u₁ → (∃ t : ℚ, dist z o = t) →
      w024773 (G g) z o

def w184508 : Prop := ∀ G G', Lift G G' → w154865 G'

def w047073 (G : ℕ → ℕ) : Prop :=
===== Arithmetic/project-05/src/P/M76318.lean
module
public import P.M57681

@[expose] public section

noncomputable section

namespace w387988.w703637

open Polynomial Finset Real NumberField IsDedekindDomain Module w351061 w387988

def w790225 (X₀ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ), Squarefree (F.map (Int.castRingHom ℚ)) →
    ∀ e H : ℕ, w841495 e H F → ∀ k : ℕ, 2 ≤ k → ∀ (a b : ℕ) (X : ℝ), (X₀ n e H k a b : ℝ) ≤ X →
      ∀ lo hi : Fin n → ℤ, w915541 X (1 / ((a : ℝ) + 1)) lo hi →
        |(w485428 F k lo hi : ℝ) - w491412 F k * #(Icc lo hi)| ≤
          #(Icc lo hi) / ((b : ℝ) + 1)

def w103054 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, w123754 C → w790225 (w934461 C)

def w538461 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) →
    Computable (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      w934461 C x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)

def w063681 : Prop :=
  ∀ (n : ℕ) (P Q : MvPolynomial (Fin n) ℤ) (e₁ e₂ H₁ H₂ : ℕ), w841495 e₁ H₁ P → w841495 e₂ H₂ Q →
    w841495 (e₁ + e₂) ((e₁ + 1) ^ n * H₁ * H₂) (P * Q)

def w836877 : Prop :=
  ∀ (n : ℕ) (F A B : MvPolynomial (Fin n) ℤ) (e H : ℕ), F = A * B → F ≠ 0 → w841495 e H F →
    w841495 e (w924002 n e H) A

def w629299 : Prop :=
  ∀ (n : ℕ) (A B : MvPolynomial (Fin (n + 1)) ℤ) (e H : ℕ), w456105 ![A, B] →
    w841495 e H A → w841495 e H B →
      ∃ (α β : MvPolynomial (Fin (n + 1)) ℤ) (R : MvPolynomial (Fin n) ℤ), R ≠ 0 ∧
        α * A + β * B = MvPolynomial.rename Fin.succ R ∧
        w841495 (w133703 e) (w760634 n e H) R

def w542336 : Prop := w063681 → w629299

def w967755 : Prop :=
  ∀ (n s : ℕ) (G : Fin s → MvPolynomial (Fin (n + 1)) ℤ) (e H : ℕ), w456105 G →
===== Arithmetic/project-03/src/P/M99718.lean
module
public import P.M43764

@[expose] public section

noncomputable section
namespace w387988.Integral
open NumberField Height Module Polynomial w439130.V w351061 w387988.w897473

section Defs
variable {F : Type} [Field F] [NumberField F]

def w113246 (a b c x : F) : Prop := ∀ (w : FinitePlace F) (u : F), w 6 = 1 → w c = 1 → w (u ^ 4 * a) ≤ 1 →
  w (u ^ 6 * b) ≤ 1 → w (u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2)) = 1 → w (u ^ 2 * x) ≤ 1

def w967160 (a b c : F) : Set (F × F) := {p | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ w113246 a b c p.1}

def w557612 (a b x : F) : ℝ := logHeight ![x ^ 6, a ^ 3, b ^ 2] / (12 * finrank ℚ F)

def w011551 {R : Type} [CommRing R] (n : ℕ) (φ : R[X]) (x y : R) : R :=
  ∑ i ∈ Finset.range (n + 1), φ.coeff i * x ^ i * y ^ (n - i)

def w285537 {k : Type} [Field k] (n : ℕ) (φ : k[X]) : Prop :=
  Squarefree φ ∧ (φ.natDegree = n ∨ φ.natDegree + 1 = n)
end Defs

def w246712 : Prop := ∃ N : ℕ, ∀ a b : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
  (∀ p : ℕ, p.Prime → 5 ≤ p → ¬ ((p : ℤ) ^ 4 ∣ a ∧ (p : ℤ) ^ 6 ∣ b)) →
    {P : ℚ × ℚ | P.2 ^ 2 = P.1 ^ 3 + a * P.1 + b ∧
      ∀ p : ℕ, p.Prime → p ∣ P.1.den → (p : ℤ) ∣ 6 * (4 * a ^ 3 + 27 * b ^ 2)}.encard ≤ N

def w593331 : Prop := ∀ (F : Type) [Field F] [NumberField F] (c : F), c ≠ 0 → ∃ N : ℕ, ∀ a b : F,
  4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (w967160 a b c).encard ≤ N

def w847054 : Prop := ∃ N : ℕ, ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ a b c : F, c ≠ 0 → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → N < (w967160 a b c).encard →
    ∃ u : F, u ≠ 0 ∧ ht (u ^ 4 * a) + ht (u ^ 6 * b) ≤ ht c + C * (1 + Real.log |(discr F : ℝ)|)

def w601448 : Prop := ∀ d c : ℕ, c ≠ 0 → ∃ N : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ a b : F, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (w967160 a b (c : F)).encard ≤ N

def w462778 : Prop := ∀ n, 3 ≤ n → ∃ N C : ℕ, ∀ (φ : ℤ[X]) (H : ℕ) (m : ℤ),
  w285537 n (φ.map (Int.castRingHom ℚ)) → (∀ i, |φ.coeff i| ≤ H) → C * H ^ C < |m| →
    {p : ℤ × ℤ | w011551 n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.encard ≤ N

===== Arithmetic/project-03/src/P/M88671.lean
module
public import P.M70680

@[expose] public section

noncomputable section

namespace w387988.w623502

open NumberField Module Polynomial IntermediateField
open w387988.w897473 w387988.w295499

def w302314 : Prop :=
  ∀ (k : Type) [Field k] (g : (PowerSeries k)[X]) (b : k),
    PowerSeries.constantCoeff (g.eval (PowerSeries.C b)) = 0 →
      PowerSeries.constantCoeff (g.derivative.eval (PowerSeries.C b)) ≠ 0 →
        ∃ s : PowerSeries k, PowerSeries.constantCoeff s = b ∧ g.eval s = 0

def w974758 : Prop := w302314 → w169889

def w175181 : Prop :=
  ∀ (k K E : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field E] [Algebra k E]
    [Algebra K E] [IsScalarTower k K E] (φ : K →ₐ[k] LaurentSeries k) (f : K) (r : E)
    (s : PowerSeries k) (q : k), K⟮r⟯ = ⊤ → r ^ 2 = algebraMap K E f →
      φ f = (s : LaurentSeries k) → PowerSeries.constantCoeff s = q ^ 2 → q ≠ 0 →
        ∃ ψ : E →ₐ[k] LaurentSeries k, ∀ x : K, ψ (algebraMap K E x) = φ x

def w850810 : Prop := w302314 → w175181

def w108508 : Prop :=
  ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (ψ : E →ₐ[k] LaurentSeries k),
    (∀ x : E, IsAlgebraic k x → ∃ c : k, algebraMap k E c = x) ∧
      ∃ O ∈ v566686 k E, ∀ (x : E) (s : PowerSeries k), ψ x = (s : LaurentSeries k) →
        O.valuation (x - algebraMap k E (PowerSeries.constantCoeff s)) < 1

def w135718 : Prop :=
  ∀ (k : Type) [Field k] (G : k[X][X]), Irreducible G → 0 < G.natDegree →
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t y : K), w887255 G t y

def w756882 {k : Type} [Field k] (G : k[X][X]) (x : k) : Prop :=
  (G.map (evalRingHom x)).natDegree = G.natDegree ∧ (G.map (evalRingHom x)).Separable

def w924157 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (G : k[X][X]) (n : ℕ), Irreducible G → 2 ≤ G.natDegree →
    w027929 G n → (∀ x : k, {y : k | G.evalEval x y = 0}.encard ≤ n) ∧


---

## Assistant

_Thinking:_

Analyzing a combinatorial geometry cluster about 20-point configurations and projective plane lines for project-05.

_Thinking:_

Extending analysis to effective polynomial counting and uniform integral point bounds with Hensel lemma support.

_Thinking:_

Finalizing the module selection and estimating the naming effort and file size impact.

_Thinking:_

Refining the module selection to reduce collisions and estimating the signature extraction cost.

_Thinking:_

Locking the scope to 36 modules and switching to full-name keys with leaf-level conflict handling.

_Thinking:_

Extending namespace naming with leaf-level collision checks and low-confidence labels.

_Thinking:_

Shifting to incremental file writes and batch signature extraction for selected modules.

_Thinking:_

Finalizing the module selection and decl count estimates for the batch write plan.

Scope locked: top-10 hubs/root + top-5 boundary/pair + class-defining and foundation modules (~45 modules). Checking variant differences and decl counts for that exact set before reading.

**Tool: shell**

**Input:**
```json
{
  "command": "python3 - << 'PY'\nimport sqlite3, collections\ncon=sqlite3.connect('index/repo.sqlite'); con.row_factory=sqlite3.Row\nsel357=['P.M74183','P.M10674','P.M88122','P.M62551','P.M68071','P.M28661','P.M01722','P.M50030','P.M89781','P.M71103','P.M28137','P.M44118','P.M14500','P.M81211','P.M58801','P.M01175','P.M44698','P.M64137','P.M70436','P.M77116','P.M79179','P.M27881','P.M03434','P.M52415','P.M81685','P.M84136','P.M82827']\nsel387=['P.M25666','P.M29757','P.M39924','P.M99787','P.M44924','P.M62182','P.M60378','P.M48503','P.M31420','P.M01398','P.M52362','P.M65979','P.M12838','P.M06321','P.M09985','P.M10593','P.M53349','P.M43764']\ntot=0; totfull=set()\nfor m in sel357+sel387:\n    mm=con.execute(\"SELECT relpath, canonical_sha, n_variants, topo_layer FROM modules WHERE module=?\", (m,)).fetchone()\n    can=list(con.execute(\"SELECT full_name,kind,base_name FROM declarations WHERE defined_in_module=? AND defined_in_sha256=? ORDER BY line_no\", (m, mm['canonical_sha'])))\n    allv=list(con.execute(\"SELECT DISTINCT full_name, defined_in_sha256 FROM declarations WHERE defined_in_module=?\", (m,)))\n    varfulls={}\n    for f,s in allv: varfulls.setdefault(s,set()).add(f)\n    canfulls={c['full_name'] for c in can}\n    alt_only=set()\n    for s,fs in varfulls.items():\n        if s!=mm['canonical_sha']: alt_only |= (fs-canfulls)\n    kinds=collections.Counter(c['kind'] for c in can)\n    obf=sum(1 for c in can if len(c['base_name'])==7 and c['base_name'][0] in 'vw')\n    tot+=len(can); totfull|={(m,c['full_name']) for c in can}\n    print(f\"{m} topo={mm['topo_layer']} var={mm['n_variants']} can={len(can)} kinds={dict(kinds)} obfleaf={obf} alt_only_fulls={len(alt_only)} {sorted(alt_only)[:4]}\")\nprint(\"TOTAL canonical decls\", tot, \"distinct (mod,full)\", len(totfull))\nPY"
}
```

P.M74183 topo=47 var=2 can=24 kinds={'theorem': 24} obfleaf=21 alt_only_fulls=1 ['w357961.w080701.w063112.w036289']
P.M10674 topo=15 var=2 can=48 kinds={'theorem': 48} obfleaf=48 alt_only_fulls=0 []
P.M88122 topo=19 var=2 can=12 kinds={'theorem': 12} obfleaf=12 alt_only_fulls=0 []
P.M62551 topo=62 var=2 can=39 kinds={'theorem': 38, 'def': 1} obfleaf=39 alt_only_fulls=12 ['w357961.w080701.w138602', 'w357961.w080701.w140354', 'w357961.w080701.w170214', 'w357961.w080701.w204848']
P.M68071 topo=57 var=2 can=21 kinds={'theorem': 21} obfleaf=21 alt_only_fulls=1 ['w357961.w080701.w981716']
P.M28661 topo=55 var=2 can=91 kinds={'structure': 3, 'def': 17, 'theorem': 71} obfleaf=82 alt_only_fulls=25 ['w357961.w080701.w068260', 'w357961.w080701.w131718', 'w357961.w080701.w188270', 'w357961.w080701.w189136']
P.M01722 topo=53 var=2 can=27 kinds={'theorem': 27} obfleaf=27 alt_only_fulls=1 ['w357961.w080701.v724198.w658137']
P.M50030 topo=66 var=2 can=29 kinds={'theorem': 29} obfleaf=29 alt_only_fulls=2 ['w357961.w080701.w352282.w438976', 'w357961.w080701.w352282.w540808']
P.M89781 topo=93 var=2 can=22 kinds={'abbrev': 1, 'structure': 1, 'theorem': 20} obfleaf=18 alt_only_fulls=1 ['w357961.w080701.w999431']
P.M71103 topo=18 var=2 can=34 kinds={'theorem': 34} obfleaf=34 alt_only_fulls=1 ['w357961.w560912.w313425']
P.M28137 topo=9 var=2 can=67 kinds={'theorem': 63, 'def': 4} obfleaf=67 alt_only_fulls=1 ['w357961.w560388.w846893.w875861']
P.M44118 topo=8 var=2 can=42 kinds={'theorem': 41, 'def': 1} obfleaf=42 alt_only_fulls=2 ['w357961.w560388.w846893.w632716', 'w357961.w560388.w846893.w850502']
P.M14500 topo=6 var=2 can=6 kinds={'def': 1, 'theorem': 5} obfleaf=6 alt_only_fulls=0 []
P.M81211 topo=10 var=2 can=25 kinds={'def': 1, 'theorem': 24} obfleaf=25 alt_only_fulls=2 ['w357961.w560388.w846893.w270500.w170495', 'w357961.w560388.w846893.w270500.w425040']
P.M58801 topo=18 var=2 can=14 kinds={'def': 2, 'theorem': 12} obfleaf=14 alt_only_fulls=0 []
P.M01175 topo=0 var=1 can=6 kinds={'class': 3, 'def': 3} obfleaf=5 alt_only_fulls=0 []
P.M44698 topo=0 var=1 can=1 kinds={'class': 1} obfleaf=1 alt_only_fulls=0 []
P.M64137 topo=0 var=1 can=49 kinds={'class': 1, 'def': 38, 'abbrev': 4, 'structure': 6} obfleaf=43 alt_only_fulls=0 []
P.M70436 topo=3 var=1 can=7 kinds={'class': 1, 'def': 5, 'structure': 1} obfleaf=6 alt_only_fulls=0 []
P.M77116 topo=10 var=1 can=16 kinds={'class': 1, 'def': 10, 'abbrev': 5} obfleaf=13 alt_only_fulls=0 []
P.M79179 topo=56 var=2 can=12 kinds={'class': 1, 'theorem': 1, 'def': 10} obfleaf=10 alt_only_fulls=0 []
P.M27881 topo=38 var=2 can=35 kinds={'class': 1, 'abbrev': 1, 'theorem': 31, 'def': 1, 'structure': 1} obfleaf=35 alt_only_fulls=0 []
P.M03434 topo=3 var=2 can=8 kinds={'structure': 6, 'def': 2} obfleaf=8 alt_only_fulls=0 []
P.M52415 topo=1 var=2 can=19 kinds={'structure': 5, 'theorem': 5, 'def': 8, 'inductive': 1} obfleaf=15 alt_only_fulls=0 []
P.M81685 topo=2 var=2 can=6 kinds={'structure': 2, 'def': 3, 'theorem': 1} obfleaf=6 alt_only_fulls=0 []
P.M84136 topo=38 var=2 can=27 kinds={'structure': 4, 'def': 16, 'abbrev': 2, 'theorem': 4, 'inductive': 1} obfleaf=18 alt_only_fulls=0 []
P.M82827 topo=1 var=1 can=8 kinds={'abbrev': 2, 'structure': 2, 'def': 4} obfleaf=7 alt_only_fulls=0 []
P.M25666 topo=10 var=2 can=31 kinds={'def': 31} obfleaf=31 alt_only_fulls=0 []
P.M29757 topo=3 var=1 can=70 kinds={'def': 70} obfleaf=70 alt_only_fulls=0 []
P.M39924 topo=11 var=1 can=20 kinds={'def': 19, 'structure': 1} obfleaf=19 alt_only_fulls=0 []
P.M99787 topo=3 var=1 can=33 kinds={'lemma': 14, 'theorem': 18, 'def': 1} obfleaf=33 alt_only_fulls=0 []
P.M44924 topo=133 var=1 can=16 kinds={'theorem': 13, 'def': 2, 'lemma': 1} obfleaf=16 alt_only_fulls=0 []
P.M62182 topo=6 var=1 can=31 kinds={'def': 31} obfleaf=31 alt_only_fulls=0 []
P.M60378 topo=140 var=1 can=19 kinds={'theorem': 19} obfleaf=19 alt_only_fulls=0 []
P.M48503 topo=139 var=1 can=28 kinds={'def': 27, 'structure': 1} obfleaf=28 alt_only_fulls=0 []
P.M31420 topo=7 var=1 can=32 kinds={'def': 32} obfleaf=32 alt_only_fulls=0 []
P.M01398 topo=9 var=3 can=21 kinds={'def': 20, 'structure': 1} obfleaf=21 alt_only_fulls=2 ['w387988.w693672', 'w387988.w899367']
P.M52362 topo=123 var=1 can=15 kinds={'def': 14, 'structure': 1} obfleaf=15 alt_only_fulls=0 []
P.M65979 topo=4 var=1 can=11 kinds={'lemma': 9, 'theorem': 2} obfleaf=11 alt_only_fulls=0 []
P.M12838 topo=126 var=1 can=18 kinds={'theorem': 17, 'def': 1} obfleaf=18 alt_only_fulls=0 []
P.M06321 topo=127 var=1 can=11 kinds={'theorem': 11} obfleaf=11 alt_only_fulls=0 []
P.M09985 topo=127 var=1 can=10 kinds={'theorem': 10} obfleaf=10 alt_only_fulls=0 []
P.M10593 topo=137 var=1 can=19 kinds={'structure': 1, 'def': 18} obfleaf=17 alt_only_fulls=0 []
P.M53349 topo=132 var=1 can=23 kinds={'def': 21, 'structure': 2} obfleaf=23 alt_only_fulls=0 []
P.M43764 topo=126 var=1 can=55 kinds={'structure': 1, 'def': 53, 'theorem': 1} obfleaf=52 alt_only_fulls=0 []
TOTAL canonical decls 1158 distinct (mod,full) 1158


---

## Assistant

_Thinking:_



1,158 canonical declarations in scope (~55 alt-variant helpers extra). Starting bottom-up naming with the foundation files, following Q's all-variants pattern.

**Tool: shell**

**Input:**
```json
{
  "command": "python3 - << 'PY'\nimport sqlite3\ncon=sqlite3.connect('index/repo.sqlite'); con.row_factory=sqlite3.Row\nfor m in ['P.M03434','P.M81685','P.M82827','P.M79179']:\n    mm=con.execute(\"SELECT canonical_sha, relpath FROM modules WHERE module=?\",(m,)).fetchone()\n    print(f\"\\n===== {m} ({mm['relpath']}) canonical =====\")\n    for r in con.execute(\"SELECT full_name,kind,line_no,signature FROM declarations WHERE defined_in_module=? AND defined_in_sha256=? ORDER BY line_no\", (m, mm['canonical_sha'])):\n        print(f\"L{r['line_no']} {r['kind']:9} {r['full_name']} :: {r['signature'][:340]}\")\nPY"
}
```


===== P.M03434 (P/M03434.lean) canonical =====
L13 structure w357961.w924590 :: structure w924590 (R : Type) [CommRing R] extends v747052.{u} R where rel : ∀ {ι : Type} [Fintype ι], tov747052.Sub ι → tov747052.Sub ι → ℝ≥0∞ w644840 : ∀ {ι} [Fintype ι] {A B : tov747052.Sub ι}, A ≤ B → rel A B = 0 w961613 : ∀ {ι} [Fintype ι] (A B : tov747052.Sub ι), rel A (A ⊓ B) = rel A B rel_add : ∀ {ι} [Fintype ι] {A B C : tov747052.
L21 structure w357961.w924590.v875870 :: structure w924590.v875870 {R : Type} [CommRing R] (M : w924590.{u} R) : Prop where up : ∀ {ι} [Fintype ι] (A : ℕ → M.tov747052.Sub ι), Monotone A → (⨆ n, M.rel (A n) (A 0)) ≠ ∞ → ∃ B, (∀ n, M.rel (A n) B = 0) ∧ Tendsto (fun n => M.rel B (A n)) atTop (𝓝 0) down : ∀ {ι} [Fintype ι] (A : ℕ → M.tov747052.Sub ι), Antitone A → (⨆ n, M.rel (A 0)
L27 structure w357961.w961244 :: structure w961244 (R : Type) [CommRing R] extends w924590.{u} R where strict : ∀ {ι} [Fintype ι] {A B : tov747052.Sub ι}, rel A B = 0 → A ≤ B complete : tow924590.v875870
L31 structure w357961.w322504 :: structure w322504 (R : Type) [CommRing R] extends w961244.{u} R where fin : rel (⊤ : tov747052.Sub Unit) ⊥ ≠ ∞
L34 structure w357961.w433160 :: structure w433160 {R : Type} [CommRing R] (M : v747052.{u} R) (rel : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → ℝ≥0∞) : Prop where w644840 : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → rel A B = 0 w961613 : ∀ {ι} [Fintype ι] (A B : M.Sub ι), rel A (A ⊓ B) = rel A B rel_add : ∀ {ι} [Fintype ι] {A B C : M.Sub ι}, C ≤ B → B ≤ A → rel A C =
L41 def       w357961.w924590.v376620 :: @[reducible] def w924590.v376620 {R : Type} [CommRing R] (M : v747052.{u} R) (rel : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → ℝ≥0∞) (h : w433160 M rel) : w924590.{u} R where tov747052
L49 structure w357961.w788805 :: structure w788805 {R : Type} [CommRing R] (M : w924590.{u} R) : Prop where strict : ∀ {ι} [Fintype ι] {A B : M.tov747052.Sub ι}, M.rel A B = 0 → A ≤ B complete : M.v875870 fin : M.rel (⊤ : M.tov747052.Sub Unit) ⊥ ≠ ∞
L53 def       w357961.w322504.v376620 :: @[reducible] def w322504.v376620 {R : Type} [CommRing R] (M : w924590.{u} R) (h : w788805 M) : w322504.{u} R where tow924590

===== P.M81685 (P/M81685.lean) canonical =====
L13 structure w357961.w560912 :: @[ext] structure w560912 (L : Type*) [w694147 L] where step : ℝ → L anti : Antitone step left : ∀ a, step a = ⨅ b ∈ Set.Iio a, step b top : ⨆ a, step a = ⊤ bot : ⨅ a, step a = ⊥ w143785 : IntegrableOn (fun a => a * val (step a)) (Set.Ioi 0) w394606 : IntegrableOn (fun a => a * (v296260 L - val (step a))) (Set.Iio 0)
L22 structure w357961.w023178 :: structure w023178 {L : Type*} [w694147 L] (step : ℝ → L) : Prop where anti : Antitone step left : ∀ a, step a = ⨅ b ∈ Set.Iio a, step b top : ⨆ a, step a = ⊤ bot : ⨅ a, step a = ⊥ w143785 : IntegrableOn (fun a => a * val (step a)) (Set.Ioi 0) w394606 : IntegrableOn (fun a => a * (v296260 L - val (step a))) (Set.Iio 0)
L32 def       w357961.w560912.v376620 :: @[reducible] def v376620 (s : ℝ → L) (h : w023178 s) : w560912 L
L33 theorem   w357961.w560912.w567275 :: theorem w567275 (x : w560912 L) : w023178 x.step
L34 def       w357961.w560912.w282760 :: def w282760 (x y : w560912 L) (r : ℝ) : ℝ
L35 def       w357961.w560912.w823143 :: def w823143 (x y : w560912 L) : ℝ

===== P.M82827 (P/M82827.lean) canonical =====
L13 abbrev    w357961.v297605 :: abbrev v297605
L15 structure w357961.Flat :: structure Flat extends v412880 v297605 where w749239 : ∀ p q, tov412880.d p q = dist p q
L23 def       w357961.Flat.w735106 :: def w735106 : Prop
L25 def       w357961.Flat.w844658 :: noncomputable def w844658 {V : Type} [Fintype V] (y : V → v297605) : ℝ
L30 def       w357961.w303269 :: def w303269 (O : w724855) : Prop
L32 abbrev    w357961.w873584 :: abbrev w873584 : Prop
L34 def       w357961.Flat.w684939 :: def Flat.w684939 (F : Flat) (x : w048932 v297605) (S : Finset ℕ) (s H c : ℝ) : Prop
L40 structure w357961.w039973 :: structure w039973 where K : Set Flat closed : IsClosed K w475112 : ∀ G ∈ K, G.w735106 F : Flat mem : F ∈ K minimal : ∀ G ∈ K, G.w098372 F.tov412880 → G = F liouville : ∀ (L : List (w048932 v297605)) (δ κ : ℝ), (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) → 0 < δ → 0 < κ → ∃ C : ℝ, ∀ (x : w048932 v297605) (N v s H : ℝ) (S : Finset ℕ), Integral x.T → x.T ≠ 

===== P.M79179 (P/M79179.lean) canonical =====
L13 class     w357961.w058570.IsDense :: class w058570.IsDense {K : Type} [Field K] (W : w058570 K) : Prop where dense : ∀ (ι : Type) [Fintype ι], W.M.w056596 W.v160903 ι = Set.univ w641148 : ∃ α : K, α ≠ 0 ∧ α ≠ 1
L20 theorem   w357961.w080701.w027568 :: theorem w027568 : ∀ (g : w328301) (c : ℝ≥0) (y : W.M.F), g • c • y = c • g • y
L23 def       w357961.w080701.w851296 :: def w851296 (Z : w131897 → Γ) : W.M.F
L24 def       w357961.w080701.w457746 :: def w457746 (I : Finset v642603) : W.M.F
L25 def       w357961.w080701.w036615.top :: def w036615.top (B : w036615) : W.M.F
L26 def       w357961.w080701.w036615.v480196 :: def w036615.v480196 (B : w036615) : W.M.F
L27 def       w357961.w080701.w850409 :: def w850409 (y : W.M.F) : Prop
L28 def       w357961.w080701.w516530 :: def w516530 (I : Finset v642603) : Set (W.M.Sub Unit)
L29 def       w357961.w080701.w788341 :: def w788341 (I : Finset v642603) {ι : Type} [Fintype ι] (S : W.M.Sub ι) : Prop
L30 def       w357961.w080701.w117804 :: def w117804 (I : Finset v642603) (y : W.M.F) : Prop
L31 def       w357961.w080701.w036615.w932892 :: def w036615.w932892 (B : w036615) (y : W.M.F) : Prop
L32 def       w357961.w080701.w523772 :: def w523772 {L : Type} [w694147 L] (x : w560912 L) : Prop


---

## Assistant

_Thinking:_



**Tool: shell**

**Input:**
```json
{
  "command": "wc -l Arithmetic/project-01/src/P/M82827.lean Arithmetic/project-01/src/P/M81685.lean Arithmetic/project-01/src/P/M79179.lean Arithmetic/project-01/src/P/M03434.lean"
}
```

      53 Arithmetic/project-01/src/P/M82827.lean
      38 Arithmetic/project-01/src/P/M81685.lean
      36 Arithmetic/project-01/src/P/M79179.lean
      59 Arithmetic/project-01/src/P/M03434.lean
     186 total


---

## Assistant

**Tool: read**

**Input:**
```json
{
  "path": "Arithmetic/project-01/src/P/M82827.lean"
}
```

Read file Arithmetic/project-01/src/P/M82827.lean, lines 1-53
1: module
2: 
3: public import P.M64375
4: 
5: @[expose] public section
6: 
7: open Finset Filter Topology
8: 
9: namespace w357961
10: 
11: variable {V : Type} {X : V → Type}
12: 
13: abbrev v297605 := EuclideanSpace ℝ (Fin 2)
14: 
15: structure Flat extends v412880 v297605 where
16:   w749239 : ∀ p q, tov412880.d p q = dist p q
17: 
18: namespace Flat
19: variable (F : Flat)
20: 
21: instance : TopologicalSpace Flat := TopologicalSpace.induced (fun F => F.val) inferInstance
22: 
23: def w735106 : Prop := ∀ (x : w048932 v297605) (t : ℝ), 0 ≤ t → F.val { x with y := fun v => t • x.y v } = t * F.val x
24: 
25: noncomputable def w844658 {V : Type} [Fintype V] (y : V → v297605) : ℝ :=
26:   (∫ θ in (0 : ℝ)..2 * Real.pi, ⨆ v, (y v 0 * Real.cos θ + y v 1 * Real.sin θ)) / 2
27: 
28: end Flat
29: 
30: def w303269 (O : w724855) : Prop := ∃ F : Flat, F.v974137 O
31: 
32: abbrev w873584 : Prop := w303269 w724855.v233276
33: 
34: def Flat.w684939 (F : Flat) (x : w048932 v297605) (S : Finset ℕ) (s H c : ℝ) : Prop :=
35:   ∃ᶠ m : ℕ in atTop, ∃ (b : ℕ → ℕ) (y : ℕ → (∀ v, Fin m → x.X v) → ℚ),
36:     (∀ p ∈ S, Integral (y p) ∧ (∀ z, |(y p z : ℝ)| ≤ Real.exp (H * m)) ∧
37:       (∀ z, ∃ n : ℤ, w857491 m x.T z - y p z = p ^ b p * n) ∧ (y p ≠ 0 → F.val (w156992 (y p) x.y) ≤ s * m)) ∧
38:     ∀ z, |(w857491 m x.T z : ℝ)| * Real.exp (c * m) ≤ ∏ p ∈ S, (p : ℝ) ^ b p
39: 
40: structure w039973 where
41:   K : Set Flat
42:   closed : IsClosed K
43:   w475112 : ∀ G ∈ K, G.w735106
44:   F : Flat
45:   mem : F ∈ K
46:   minimal : ∀ G ∈ K, G.w098372 F.tov412880 → G = F
47:   liouville : ∀ (L : List (w048932 v297605)) (δ κ : ℝ), (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) → 0 < δ → 0 < κ → ∃ C : ℝ,
48:     ∀ (x : w048932 v297605) (N v s H : ℝ) (S : Finset ℕ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N →
49:       x.w185712 N → (∀ p ∈ S, p.Prime) →
50:       (∀ G ∈ K, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
51:       F.w684939 x S s H (C * N) → v - κ * N ≤ max s 0
52: 
53: end w357961

**Tool: read**

**Input:**
```json
{
  "path": "Arithmetic/project-01/src/P/M81685.lean"
}
```

Read file Arithmetic/project-01/src/P/M81685.lean, lines 1-38
1: module
2: 
3: public import P.M49428
4: 
5: @[expose] public section
6: 
7: open Filter Topology MeasureTheory
8: open scoped NNReal ENNReal BigOperators
9: noncomputable section
10: namespace w357961
11: universe u
12: 
13: @[ext] structure w560912 (L : Type*) [w694147 L] where
14:   step : ℝ → L
15:   anti : Antitone step
16:   left : ∀ a, step a = ⨅ b ∈ Set.Iio a, step b
17:   top : ⨆ a, step a = ⊤
18:   bot : ⨅ a, step a = ⊥
19:   w143785 : IntegrableOn (fun a => a * val (step a)) (Set.Ioi 0)
20:   w394606 : IntegrableOn (fun a => a * (v296260 L - val (step a))) (Set.Iio 0)
21: 
22: structure w023178 {L : Type*} [w694147 L] (step : ℝ → L) : Prop where
23:   anti : Antitone step
24:   left : ∀ a, step a = ⨅ b ∈ Set.Iio a, step b
25:   top : ⨆ a, step a = ⊤
26:   bot : ⨅ a, step a = ⊥
27:   w143785 : IntegrableOn (fun a => a * val (step a)) (Set.Ioi 0)
28:   w394606 : IntegrableOn (fun a => a * (v296260 L - val (step a))) (Set.Iio 0)
29: 
30: namespace w560912
31: variable {L : Type*} [w694147 L]
32: @[reducible] def v376620 (s : ℝ → L) (h : w023178 s) : w560912 L := ⟨s, h.anti, h.left, h.top, h.bot, h.w143785, h.w394606⟩
33: theorem w567275 (x : w560912 L) : w023178 x.step := ⟨x.anti, x.left, x.top, x.bot, x.w143785, x.w394606⟩
34: def w282760 (x y : w560912 L) (r : ℝ) : ℝ := ∫ a, w919496.rel (x.step a) (y.step (a - r))
35: def w823143 (x y : w560912 L) : ℝ := √(2 * ∫ r in Set.Ioi (0:ℝ), (w282760 x y r + w282760 y x r))
36: end w560912
37: 
38: end w357961

**Tool: read**

**Input:**
```json
{
  "path": "Arithmetic/project-01/src/P/M79179.lean"
}
```

Read file Arithmetic/project-01/src/P/M79179.lean, lines 1-36
1: module
2: 
3: public import P.M28661
4: 
5: @[expose] public section
6: 
7: open Filter Topology MeasureTheory
8: open scoped NNReal BigOperators
9: noncomputable section
10: namespace w357961
11: open w903466 v767560
12: 
13: class w058570.IsDense {K : Type} [Field K] (W : w058570 K) : Prop where
14:   dense : ∀ (ι : Type) [Fintype ι], W.M.w056596 W.v160903 ι = Set.univ
15:   w641148 : ∃ α : K, α ≠ 0 ∧ α ≠ 1
16: 
17: namespace w080701
18: variable {K : Type} [Field K] (W : w058570 K) {Γ Δ : Type}
19: 
20: theorem w027568 : ∀ (g : w328301) (c : ℝ≥0) (y : W.M.F), g • c • y = c • g • y := W.w527087
21: instance : SMulCommClass w328301 ℝ≥0 W.M.F := ⟨w027568 W⟩
22: 
23: def w851296 (Z : w131897 → Γ) : W.M.F := W.F (w142571.F (Setoid.ker Z))
24: def w457746 (I : Finset v642603) : W.M.F := W.F (w142571.w747705 ⊤ I)
25: def w036615.top (B : w036615) : W.M.F := W.F (w142571.F B.v910903)
26: def w036615.v480196 (B : w036615) : W.M.F := B.g • w457746 W B.I
27: def w850409 (y : W.M.F) : Prop := ∀ t, y.step t ∈ W.M.w056596 W.v160903 Unit
28: def w516530 (I : Finset v642603) : Set (W.M.Sub Unit) := {U | ∃ I', Disjoint I I' ∧ U ∈ w127576 w142571.v818032 W.F I'}
29: def w788341 (I : Finset v642603) {ι : Type} [Fintype ι] (S : W.M.Sub ι) : Prop := S ∈ W.M.w056596 (w516530 W I) ι
30: def w117804 (I : Finset v642603) (y : W.M.F) : Prop := ∀ t, w788341 W I (y.step t)
31: def w036615.w932892 (B : w036615) (y : W.M.F) : Prop := w117804 W B.I (B.g⁻¹ • y)
32: def w523772 {L : Type} [w694147 L] (x : w560912 L) : Prop := ∀ k : ℕ, Integrable (fun t : ℝ => t ^ (2 * k)) x.v008408 ∧
33:   ∫ t, t ^ (2 * k) ∂x.v008408 ≤ (Nat.doubleFactorial (2 * k - 1) : ℝ) * w225675 x ^ (2 * k)
34: 
35: end w080701
36: end w357961

---

## Assistant

_Thinking:_

Mapping Lean formalization identifiers to readable API names while resolving naming collisions and clarifying probability-over-model constructions.

_Thinking:_

Assigning low and medium readability labels to Lean identifiers and proposing names for Gaussian moments and SMulCommClass.

**Tool: shell**

**Input:**
```json
{
  "command": "python3 - << 'PY'\nimport sqlite3\ncon=sqlite3.connect('index/repo.sqlite'); con.row_factory=sqlite3.Row\nfor m in ['P.M52415','P.M64137']:\n    mm=con.execute(\"SELECT canonical_sha, relpath FROM modules WHERE module=?\",(m,)).fetchone()\n    print(f\"\\n===== {m} ({mm['relpath']}) =====\")\n    for r in con.execute(\"SELECT full_name,kind,line_no,signature FROM declarations WHERE defined_in_module=? AND defined_in_sha256=? ORDER BY line_no\", (m, mm['canonical_sha'])):\n        print(f\"L{r['line_no']} {r['kind']:9} {r['full_name']} :: {r['signature'][:300]}\")\nPY"
}
```


===== P.M52415 (P/M52415.lean) =====
L13 structure w357961.v747052 :: structure v747052 (R : Type) [CommRing R] : Type (max 1 (u + 1)) where W : Type u [w517436 : AddCommGroup W] [mod : Module R W] D : ∀ ι : Type, Set (Submodule R (ι → W)) bot_mem : ∀ ι [Fintype ι], ⊥ ∈ D ι inf_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊓ B ∈ D ι sup_mem : ∀ {ι} [Fintype ι] 
L27 theorem   w357961.v747052.v857113 :: theorem v857113 (ι : Type) [Fintype ι] : ⊤ ∈ M.D ι
L31 theorem   w357961.v747052.w924240 :: theorem w924240 {ι κ : Type} [Fintype ι] [Fintype κ] {A B} (hA : A ∈ M.D ι) (hB : B ∈ M.D κ) : w530411 A B ∈ M.D (ι ⊕ κ)
L34 theorem   w357961.v747052.v884146 :: theorem v884146 {ι J : Type} [Fintype ι] [Finite J] {A : J → Submodule R (ι → M.W)} (h : ∀ j, A j ∈ M.D ι) : ⨅ j, A j ∈ M.D ι
L39 def       w357961.v747052.Sub :: def Sub (ι : Type) : Type u
L47 def       w357961.v747052.Sub.map :: def Sub.map (t : Matrix κ ι R) (A : M.Sub ι) : M.Sub κ
L48 def       w357961.v747052.Sub.v663963 :: def Sub.v663963 (t : Matrix κ ι R) (B : M.Sub κ) : M.Sub ι
L49 def       w357961.v747052.Sub.w530411 :: def Sub.w530411 (A : M.Sub ι) (B : M.Sub κ) : M.Sub (ι ⊕ κ)
L50 theorem   w357961.v747052.w760036 :: theorem w760036 {J : Type} [Fintype J] (A : J → M.Sub ι) : (⨅ j, (A j).1.comap (LinearMap.funLeft R M.W fun i => (i, j))) ∈ M.D (ι × J)
L53 def       w357961.v747052.Sub.v361912 :: def Sub.v361912 {J : Type} [Fintype J] (A : J → M.Sub ι) : M.Sub (ι × J)
L55 theorem   w357961.v747052.v027533 :: theorem v027533 (ι : Type) [Fintype ι] (U : M.Sub Unit) : (⨅ i : ι, U.1.comap (LinearMap.pi fun _ => LinearMap.proj i) : Submodule R (ι → M.W)) ∈ M.D ι
L61 def       w357961.v747052.Sub.pow :: def Sub.pow (ι : Type) [Fintype ι] (U : M.Sub Unit) : M.Sub ι
L63 def       w357961.v747052.Sub.v345744 :: def Sub.v345744 (v : ι → R) (U : M.Sub Unit) : M.Sub ι
L64 structure w357961.v747052.Hom :: structure Hom (M : v747052.{u} R) (N : v747052.{u} R) where app : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (N.Sub ι) w169061 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) A, app κ (A.map t) = (app ι A).map t w884161 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) B, app ι (B
L68 structure w357961.v747052.v341837 :: structure v341837 (M : v747052.{u} R) where le : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → Prop of_le : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → le A B trans : ∀ {ι} [Fintype ι] {A B C : M.Sub ι}, le A B → le B C → le A C inf : ∀ {ι} [Fintype ι] {A B : M.Sub ι} (C), le A B → le (A ⊓ C) (B ⊓ C)
L80 inductive w357961.v747052.v968609 :: inductive v968609 (𝒰 : Set (M.Sub Unit)) : ∀ (ι : Type) [Fintype ι], M.Sub ι → Prop
L88 structure w357961.v747052.w696799 :: structure v747052.w696799 {R : Type} [CommRing R] (G : Type) [Group G] (M : v747052.{u} R) where hom : G → M.Hom M one : ∀ ι [Fintype ι] A, (hom 1).app ι A = A mul : ∀ g h ι [Fintype ι] A, (hom (g * h)).app ι A = (hom g).app ι ((hom h).app ι A)
L92 structure w357961.w520108 :: structure w520108 (R : Type) [CommRing R] (W : Type u) [AddCommGroup W] [Module R W] (D : ∀ ι : Type, Set (Submodule R (ι → W))) : Prop where bot_mem : ∀ ι [Fintype ι], ⊥ ∈ D ι inf_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊓ B ∈ D ι sup_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A
L99 def       w357961.v747052.v376620 :: @[reducible] def v747052.v376620 {R : Type} [CommRing R] (W : Type u) [AddCommGroup W] [Module R W] (D : ∀ ι : Type, Set (Submodule R (ι → W))) (h : w520108 R W D) : v747052.{u} R where W

===== P.M64137 (P/M64137.lean) =====
L13 class     w357961.w855532 :: class w855532 (N : Type) where size : N → ℕ two_le : ∀ n, 2 ≤ size n
L17 def       w357961.w656522 :: def w656522 : Type
L21 def       w357961.v642603 :: def v642603 : Type
L27 abbrev    w357961.v257026 :: abbrev v257026 : Type
L29 abbrev    w357961.v973332 :: abbrev v973332 : Type
L35 def       w357961.w253013 :: def w253013 (I : Finset N) : v973332 N
L37 def       w357961.v187697 :: def v187697 (I : Finset N) : v973332 N
L39 def       w357961.v973332.w662836 :: def v973332.w662836 (Y : v973332 N) (I : Finset N) : Prop
L41 def       w357961.Renaming :: def Renaming (g : Equiv.Perm (v257026 N)) (I : Finset N) : Prop
L44 def       w357961.w663204 :: def w663204 (g : Equiv.Perm (v257026 N)) : Prop
L46 def       w357961.v973332.move :: def v973332.move (g : Equiv.Perm (v257026 N)) (Y : v973332 N) : v973332 N
L48 def       w357961.v973109 :: def v973109 (I : Finset N) (a : (n : I) → Fin (w855532.size (n : N))) : v257026 N
L52 def       w357961.w536605 :: noncomputable def w536605 (I : Finset N) (Y : v973332 N) : ℝ
L57 abbrev    w357961.w142571 :: abbrev w142571 (N : Type) [w855532 N] : Type
L61 def       w357961.w142571.v377247 :: def v377247 (x : w142571 N) (I : Finset N) (t : ℝ) : v973332 N
L63 structure w357961.w142571.w892331 :: structure w892331 (x : w142571 N) (I : Finset N) : Prop where mono : Monotone x finite : (Set.range x).Finite left : ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, x s = x t low : ∃ t, x t = ⊥ high : ∃ t, x t = ⊤ pos : ∀ t, 0 < t → v973332.w662836 (x t) I neg : ∀ t, t ≤ 0 → x t = x.v377247 I t ⊓ v187697 I
L72 def       w357961.w142571.v818032 :: def v818032 (x : w142571 N) : Prop
L73 def       w357961.w142571.v887503 :: def v887503 (x : w142571 N) : Prop
L75 def       w357961.w142571.F :: noncomputable def F (Y : v973332 N) : w142571 N
L76 def       w357961.w142571.w747705 :: noncomputable def w747705 (Y : v973332 N) (I : Finset N) : w142571 N
L78 def       w357961.w142571.v665726 :: noncomputable def v665726 : w142571 N
L79 def       w357961.w142571.v563462 :: noncomputable def v563462 (ξ : ℝ) (x : w142571 N) : w142571 N
L80 def       w357961.w142571.add :: noncomputable def add (x x' : w142571 N) : w142571 N
L82 def       w357961.w142571.move :: def move (g : Equiv.Perm (v257026 N)) (x : w142571 N) : w142571 N
L83 def       w357961.w142571.lift :: noncomputable def lift (ϱ : ℝ) (I : Finset N) (x : w142571 N) : w142571 N
L86 def       w357961.w142571.w882850 :: def w882850 (I : Finset N) (x x' : w142571 N) : Prop
L89 def       w357961.w142571.v538031 :: noncomputable def v538031 (x : w142571 N) (I : Finset N) (h : ℝ) : ℝ
L92 def       w357961.w142571.w401833 :: noncomputable def w401833 (I : Finset N) (x x' : w142571 N) : ℝ
L95 def       w357961.w142571.w368385 :: noncomputable def w368385 (I : Finset N) (x x' : w142571 N) : ℝ
L100 structure w357961.w911996 :: structure w911996 (N : Type) [w855532 N] (ρ κ : Type) where v : Matrix ρ κ ℤ x : κ → w142571 N β : κ → ℝ
L108 def       w357961.w911996.v225906 :: def v225906 [DecidableEq ρ] (Q : w142571 N → Prop) (s : w911996 N ρ κ) : Prop
L111 def       w357961.w911996.w662836 :: def w662836 (s : w911996 N ρ κ) (I : Finset N) : Prop
L113 def       w357961.w911996.v108763 :: def v108763 (s : w911996 N ρ κ) (u : Matrix ρ κ' ℤ) (s' : w911996 N ρ' κ') : w911996 N (ρ ⊕ ρ') (κ ⊕ κ')
L116 def       w357961.w911996.v078602 :: def v078602 (s : w911996 N ρ κ) (s' : w911996 N ρ' κ') : w911996 N (ρ ⊕ ρ') (κ ⊕ κ')
L118 def       w357961.w911996.v930599 :: def v930599 [DecidableEq ρ] (x : ρ → w142571 N) (β : ρ → ℝ) : w911996 N ρ ρ
L120 def       w357961.w911996.w809305 :: def w809305 (f : w142571 N → w142571 N) (s : w911996 N ρ κ) : w911996 N ρ κ
L122 def       w357961.w911996.w232864 :: def w232864 (s : w911996 N ρ κ) (β : κ → ℝ) : w911996 N ρ κ
L124 def       w357961.w911996.v563462 :: noncomputable def v563462 (ξ : ℝ) (s : w911996 N ρ κ) : w911996 N ρ κ
L127 def       w357961.w911996.w680292 :: def w680292 [DecidableEq κ] (s : w911996 N ρ κ) (i : κ) (q : ℤ) (c : ℝ) : w911996 N ρ κ
L131 def       w357961.w911996.v908891 :: def v908891 (x x' : w142571 N) (ϑ : ℝ) : w911996 N Unit Bool
L136 abbrev    w357961.w473935 :: abbrev w473935 (N : Type) [w855532 N] : Type 1
L138 structure w357961.w492976 :: structure w492976 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (sh : κ → ℝ) (w : Matrix ρ κ ℝ) : Prop where nonneg : ∀ j i, 0 ≤ w j i supp : ∀ j i, v j i = 0 → w j i = 0 row : ∀ j, ∑ i, w j i = 1 col : ∀ i, ∑ j, w j i = sh i
L145 def       w357961.w082968 :: noncomputable def w082968 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (w : Matrix ρ κ ℝ) : ℝ
L149 def       w357961.w049128 :: def w049128 {ρ κ : Type} [Fintype κ] (J : w473935 N) (s : w911996 N ρ κ) (sh : κ → ℝ) : Prop
L152 structure w357961.v602443 :: structure v602443 (Q : w142571 N → Prop) (f : w473935 N) : Prop where add : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : w911996 N ρ κ) (s' : w911996 N ρ' κ'), s.v225906 Q → s'.v225906 Q → f (s.v078602 s') = f s + f s' diag : ∀ {ρ : Typ
L173 structure w357961.w988133 :: structure w988133 (Q : w142571 N → Prop) (J : w473935 N) (Δ : ℕ → w473935 N) : Prop where w727006 : ∀ ℓ, ℓ.Prime → v602443 Q (Δ ℓ) prime : ∀ ℓ : ℕ, ℓ.Prime → ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] (s : w911996 N ρ κ) (i : κ), s.v225906 Q → (s.w680292 i ℓ 1).v225906 Q 
L183 def       w357961.w480239 :: noncomputable def w480239 (d ϑ : ℝ) : ℝ
L186 structure w357961.w887255 :: structure w887255 (Q : w142571 N → Prop) (J : w473935 N) (Δ : ℕ → w473935 N) : Prop where w727006 : v602443 Q J w071617 : w988133 Q J Δ unit : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] (s : w911996 N ρ κ) (i : κ) (q : ℤ), q ≠ 0 → s.v225906 Q → (s.w680292 i q 0).v225906 Q
L198 def       w357961.w585380 :: noncomputable def w585380 (p q r a b : ℝ) : ℝ


---

## Assistant

_Thinking:_



**Tool: read**

**Input:**
```json
{
  "path": "Arithmetic/project-01/src/P/M64137.lean",
  "limit": 145
}
```

Read file Arithmetic/project-01/src/P/M64137.lean, lines 1-145
1: module
2: 
3: public import Mathlib
4: 
5: @[expose] public section
6: 
7: open Finset MeasureTheory
8: open scoped BigOperators
9: set_option warn.classDefReducibility false
10: 
11: namespace w357961
12: 
13: class w855532 (N : Type) where
14:   size : N → ℕ
15:   two_le : ∀ n, 2 ≤ size n
16: 
17: def w656522 : Type := ℕ
18: instance : DecidableEq w656522 := inferInstanceAs (DecidableEq ℕ)
19: instance : w855532 w656522 := ⟨fun _ => 2, fun _ => le_rfl⟩
20: 
21: def v642603 : Type := ℕ × ℕ
22: instance : DecidableEq v642603 := inferInstanceAs (DecidableEq (ℕ × ℕ))
23: instance : w855532 v642603 := ⟨fun n => n.1 + 2, fun _ => Nat.le_add_left _ _⟩
24: 
25: variable (N : Type) [w855532 N] [DecidableEq N]
26: 
27: abbrev v257026 : Type := (n : N) → Fin (w855532.size n)
28: 
29: abbrev v973332 : Type := Setoid (v257026 N)
30: 
31: variable {N}
32: 
33: instance (n : N) : NeZero (w855532.size n) := ⟨by have := w855532.two_le n; omega⟩
34: 
35: def w253013 (I : Finset N) : v973332 N := Setoid.ker fun (ω : v257026 N) (n : I) => ω n
36: 
37: def v187697 (I : Finset N) : v973332 N := Setoid.ker fun (ω : v257026 N) (n : {n // n ∉ I}) => ω n
38: 
39: def v973332.w662836 (Y : v973332 N) (I : Finset N) : Prop := w253013 I ≤ Y
40: 
41: def Renaming (g : Equiv.Perm (v257026 N)) (I : Finset N) : Prop :=
42:   (∀ ω, (v187697 I) (g ω) ω) ∧ ∀ ω ω', (w253013 I) ω ω' → (w253013 I) (g ω) (g ω')
43: 
44: def w663204 (g : Equiv.Perm (v257026 N)) : Prop := ∃ I, Renaming g I
45: 
46: def v973332.move (g : Equiv.Perm (v257026 N)) (Y : v973332 N) : v973332 N := Setoid.comap g.symm Y
47: 
48: def v973109 (I : Finset N) (a : (n : I) → Fin (w855532.size (n : N))) : v257026 N :=
49:   fun n => if h : n ∈ I then a ⟨n, h⟩ else 0
50: 
51: open Classical in
52: noncomputable def w536605 (I : Finset N) (Y : v973332 N) : ℝ :=
53:   𝔼 a : (n : I) → Fin (w855532.size (n : N)),
54:     -Real.log (dens (univ.filter fun b : (n : I) → Fin (w855532.size (n : N)) =>
55:       Y (v973109 I a) (v973109 I b)) : ℝ)
56: 
57: abbrev w142571 (N : Type) [w855532 N] : Type := ℝ → Setoid ((n : N) → Fin (w855532.size n))
58: 
59: namespace w142571
60: 
61: def v377247 (x : w142571 N) (I : Finset N) (t : ℝ) : v973332 N := x t ⊔ w253013 I
62: 
63: structure w892331 (x : w142571 N) (I : Finset N) : Prop where
64:   mono : Monotone x
65:   finite : (Set.range x).Finite
66:   left : ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, x s = x t
67:   low : ∃ t, x t = ⊥
68:   high : ∃ t, x t = ⊤
69:   pos : ∀ t, 0 < t → v973332.w662836 (x t) I
70:   neg : ∀ t, t ≤ 0 → x t = x.v377247 I t ⊓ v187697 I
71: 
72: def v818032 (x : w142571 N) : Prop := ∃ I, x.w892331 I
73: def v887503 (x : w142571 N) : Prop := x.v818032 ∧ ∀ t ≤ 0, x t = ⊥
74: 
75: noncomputable def F (Y : v973332 N) : w142571 N := fun t => if t ≤ 0 then ⊥ else if t ≤ 1 then Y else ⊤
76: noncomputable def w747705 (Y : v973332 N) (I : Finset N) : w142571 N :=
77:   fun t => if t ≤ -1 then ⊥ else if t ≤ 0 then Y ⊓ v187697 I else ⊤
78: noncomputable def v665726 : w142571 N := F ⊤
79: noncomputable def v563462 (ξ : ℝ) (x : w142571 N) : w142571 N := fun t => x (t / ξ)
80: noncomputable def add (x x' : w142571 N) : w142571 N :=
81:   fun t => if t ≤ 0 then x t ⊔ x' t else x t ⊓ x' t
82: def move (g : Equiv.Perm (v257026 N)) (x : w142571 N) : w142571 N := fun t => v973332.move g (x t)
83: noncomputable def lift (ϱ : ℝ) (I : Finset N) (x : w142571 N) : w142571 N :=
84:   fun t => if t ≤ 0 then x.v377247 I (t - ϱ) ⊓ v187697 I else x.v377247 I (t - ϱ)
85: 
86: def w882850 (I : Finset N) (x x' : w142571 N) : Prop :=
87:   x.w892331 I ∧ x'.w892331 I ∧ ∀ s t, x.v377247 I s ≤ x'.v377247 I t ∨ x'.v377247 I t ≤ x.v377247 I s
88: 
89: noncomputable def v538031 (x : w142571 N) (I : Finset N) (h : ℝ) : ℝ :=
90:   sSup {t | h ≤ w536605 I (x.v377247 I t)}
91: 
92: noncomputable def w401833 (I : Finset N) (x x' : w142571 N) : ℝ :=
93:   ∫ h in (0 : ℝ)..w536605 I (w253013 I), x.v538031 I h * x'.v538031 I h
94: 
95: noncomputable def w368385 (I : Finset N) (x x' : w142571 N) : ℝ :=
96:   √(∫ h in (0 : ℝ)..w536605 I (w253013 I), (x.v538031 I h - x'.v538031 I h) ^ 2)
97: 
98: end w142571
99: 
100: structure w911996 (N : Type) [w855532 N] (ρ κ : Type) where
101:   v : Matrix ρ κ ℤ
102:   x : κ → w142571 N
103:   β : κ → ℝ
104: 
105: namespace w911996
106: variable {ρ κ ρ' κ' : Type}
107: 
108: def v225906 [DecidableEq ρ] (Q : w142571 N → Prop) (s : w911996 N ρ κ) : Prop :=
109:   (∀ i, Q (s.x i)) ∧ ∀ j, ∃ i, ∀ j', s.v j' i = if j' = j then 1 else 0
110: 
111: def w662836 (s : w911996 N ρ κ) (I : Finset N) : Prop := ∀ i, (s.x i).w892331 I
112: 
113: def v108763 (s : w911996 N ρ κ) (u : Matrix ρ κ' ℤ) (s' : w911996 N ρ' κ') : w911996 N (ρ ⊕ ρ') (κ ⊕ κ') :=
114:   ⟨Matrix.fromBlocks s.v u 0 s'.v, Sum.elim s.x s'.x, Sum.elim s.β s'.β⟩
115: 
116: def v078602 (s : w911996 N ρ κ) (s' : w911996 N ρ' κ') : w911996 N (ρ ⊕ ρ') (κ ⊕ κ') := s.v108763 0 s'
117: 
118: def v930599 [DecidableEq ρ] (x : ρ → w142571 N) (β : ρ → ℝ) : w911996 N ρ ρ := ⟨1, x, β⟩
119: 
120: def w809305 (f : w142571 N → w142571 N) (s : w911996 N ρ κ) : w911996 N ρ κ := ⟨s.v, fun i => f (s.x i), s.β⟩
121: 
122: def w232864 (s : w911996 N ρ κ) (β : κ → ℝ) : w911996 N ρ κ := ⟨s.v, s.x, β⟩
123: 
124: noncomputable def v563462 (ξ : ℝ) (s : w911996 N ρ κ) : w911996 N ρ κ :=
125:   ⟨s.v, fun i => (s.x i).v563462 ξ, fun i => ξ * s.β i⟩
126: 
127: def w680292 [DecidableEq κ] (s : w911996 N ρ κ) (i : κ) (q : ℤ) (c : ℝ) : w911996 N ρ κ :=
128:   ⟨fun j i' => if i' = i then q * s.v j i' else s.v j i', s.x,
129:     fun i' => if i' = i then s.β i' + c else s.β i'⟩
130: 
131: def v908891 (x x' : w142571 N) (ϑ : ℝ) : w911996 N Unit Bool :=
132:   ⟨fun _ _ => 1, fun b => if b then x' else x, fun b => if b then ϑ else 0⟩
133: 
134: end w911996
135: 
136: abbrev w473935 (N : Type) [w855532 N] : Type 1 := ∀ {ρ κ : Type}, w911996 N ρ κ → ℝ
137: 
138: structure w492976 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (sh : κ → ℝ)
139:     (w : Matrix ρ κ ℝ) : Prop where
140:   nonneg : ∀ j i, 0 ≤ w j i
141:   supp : ∀ j i, v j i = 0 → w j i = 0
142:   row : ∀ j, ∑ i, w j i = 1
143:   col : ∀ i, ∑ j, w j i = sh i
144: 
145: noncomputable def w082968 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
[Output truncated. Continue reading with offset: 146]

---

## Assistant

_Thinking:_



**Tool: read**

**Input:**
```json
{
  "path": "Arithmetic/project-01/src/P/M52415.lean"
}
```

Read file Arithmetic/project-01/src/P/M52415.lean, lines 1-109
1: module
2: 
3: public import P.M64373
4: 
5: @[expose] public section
6: 
7: open Filter Topology MeasureTheory
8: open scoped NNReal ENNReal BigOperators
9: noncomputable section
10: namespace w357961
11: universe u
12: 
13: structure v747052 (R : Type) [CommRing R] : Type (max 1 (u + 1)) where
14:   W : Type u
15:   [w517436 : AddCommGroup W]
16:   [mod : Module R W]
17:   D : ∀ ι : Type, Set (Submodule R (ι → W))
18:   bot_mem : ∀ ι [Fintype ι], ⊥ ∈ D ι
19:   inf_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊓ B ∈ D ι
20:   sup_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊔ B ∈ D ι
21:   map_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ D ι → A.map (v089970 W t) ∈ D κ
22:   w570603 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ D κ → B.comap (v089970 W t) ∈ D ι
23: attribute [instance] v747052.w517436 v747052.mod
24: 
25: namespace v747052
26: variable {R : Type} [CommRing R] (M : v747052.{u} R)
27: theorem v857113 (ι : Type) [Fintype ι] : ⊤ ∈ M.D ι := by
28:   have h := M.w570603 (ι := ι) (κ := ι) 0 (M.bot_mem ι)
29:   convert h using 1
30:   ext x; simp [v089970, funext_iff]
31: theorem w924240 {ι κ : Type} [Fintype ι] [Fintype κ] {A B} (hA : A ∈ M.D ι) (hB : B ∈ M.D κ) :
32:     w530411 A B ∈ M.D (ι ⊕ κ) := by
33:   simpa [w530411] using M.inf_mem (M.w570603 (w996693 R Sum.inl) hA) (M.w570603 (w996693 R Sum.inr) hB)
34: theorem v884146 {ι J : Type} [Fintype ι] [Finite J] {A : J → Submodule R (ι → M.W)} (h : ∀ j, A j ∈ M.D ι) :
35:     ⨅ j, A j ∈ M.D ι := by
36:   have := Fintype.ofFinite J
37:   rw [← Finset.inf_univ_eq_iInf]
38:   exact Finset.inf_induction (M.v857113 ι) (fun _ ha _ hb => M.inf_mem ha hb) fun j _ => h j
39: def Sub (ι : Type) : Type u := {A // A ∈ M.D ι}
40: variable {M} {ι κ : Type} [Fintype ι] [Fintype κ]
41: instance : Lattice (M.Sub ι) := Subtype.lattice (fun _ _ => M.sup_mem) (fun _ _ => M.inf_mem)
42: instance : BoundedOrder (M.Sub ι) where
43:   top := ⟨⊤, M.v857113 ι⟩
44:   le_top _ := (le_top : _ ≤ (⊤ : Submodule R (ι → M.W)))
45:   bot := ⟨⊥, M.bot_mem ι⟩
46:   bot_le _ := (bot_le : (⊥ : Submodule R (ι → M.W)) ≤ _)
47: def Sub.map (t : Matrix κ ι R) (A : M.Sub ι) : M.Sub κ := ⟨A.1.map (v089970 M.W t), M.map_mem t A.2⟩
48: def Sub.v663963 (t : Matrix κ ι R) (B : M.Sub κ) : M.Sub ι := ⟨B.1.comap (v089970 M.W t), M.w570603 t B.2⟩
49: def Sub.w530411 (A : M.Sub ι) (B : M.Sub κ) : M.Sub (ι ⊕ κ) := ⟨w357961.w530411 A.1 B.1, M.w924240 A.2 B.2⟩
50: theorem w760036 {J : Type} [Fintype J] (A : J → M.Sub ι) :
51:     (⨅ j, (A j).1.comap (LinearMap.funLeft R M.W fun i => (i, j))) ∈ M.D (ι × J) :=
52:   M.v884146 fun j => by simpa using M.w570603 (w996693 R fun i => (i, j)) (A j).2
53: def Sub.v361912 {J : Type} [Fintype J] (A : J → M.Sub ι) : M.Sub (ι × J) :=
54:   ⟨⨅ j, (A j).1.comap (LinearMap.funLeft R M.W fun i => (i, j)), w760036 A⟩
55: theorem v027533 (ι : Type) [Fintype ι] (U : M.Sub Unit) :
56:     (⨅ i : ι, U.1.comap (LinearMap.pi fun _ => LinearMap.proj i) : Submodule R (ι → M.W)) ∈ M.D ι :=
57:   M.v884146 fun i => by
58:     have h := M.w570603 (w996693 R fun _ : Unit => i) U.2
59:     rw [w747602] at h
60:     exact h
61: def Sub.pow (ι : Type) [Fintype ι] (U : M.Sub Unit) : M.Sub ι :=
62:   ⟨⨅ i : ι, U.1.comap (LinearMap.pi fun _ => LinearMap.proj i), v027533 ι U⟩
63: def Sub.v345744 (v : ι → R) (U : M.Sub Unit) : M.Sub ι := U.map (Matrix.of fun i _ => v i)
64: structure Hom (M : v747052.{u} R) (N : v747052.{u} R) where
65:   app : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (N.Sub ι)
66:   w169061 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) A, app κ (A.map t) = (app ι A).map t
67:   w884161 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) B, app ι (B.v663963 t) = (app κ B).v663963 t
68: structure v341837 (M : v747052.{u} R) where
69:   le : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → Prop
70:   of_le : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → le A B
71:   trans : ∀ {ι} [Fintype ι] {A B C : M.Sub ι}, le A B → le B C → le A C
72:   inf : ∀ {ι} [Fintype ι] {A B : M.Sub ι} (C), le A B → le (A ⊓ C) (B ⊓ C)
73:   sup : ∀ {ι} [Fintype ι] {A B : M.Sub ι} (C), le A B → le (A ⊔ C) (B ⊔ C)
74:   map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A B : M.Sub ι}, le A B → le (A.map t) (B.map t)
75:   comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A B : M.Sub κ},
76:     le A B → le (A.v663963 t) (B.v663963 t)
77: end v747052
78: namespace v747052
79: variable {R : Type} [CommRing R] {M : v747052.{u} R}
80: inductive v968609 (𝒰 : Set (M.Sub Unit)) : ∀ (ι : Type) [Fintype ι], M.Sub ι → Prop
81:   | gen {U} : U ∈ 𝒰 → v968609 𝒰 Unit U
82:   | bot (ι) [Fintype ι] : v968609 𝒰 ι ⊥
83:   | inf {ι} [Fintype ι] {A B} : v968609 𝒰 ι A → v968609 𝒰 ι B → v968609 𝒰 ι (A ⊓ B)
84:   | sup {ι} [Fintype ι] {A B} : v968609 𝒰 ι A → v968609 𝒰 ι B → v968609 𝒰 ι (A ⊔ B)
85:   | map {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A} : v968609 𝒰 ι A → v968609 𝒰 κ (A.map t)
86:   | comap {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B} : v968609 𝒰 κ B → v968609 𝒰 ι (B.v663963 t)
87: end v747052
88: structure v747052.w696799 {R : Type} [CommRing R] (G : Type) [Group G] (M : v747052.{u} R) where
89:   hom : G → M.Hom M
90:   one : ∀ ι [Fintype ι] A, (hom 1).app ι A = A
91:   mul : ∀ g h ι [Fintype ι] A, (hom (g * h)).app ι A = (hom g).app ι ((hom h).app ι A)
92: structure w520108 (R : Type) [CommRing R] (W : Type u) [AddCommGroup W] [Module R W]
93:     (D : ∀ ι : Type, Set (Submodule R (ι → W))) : Prop where
94:   bot_mem : ∀ ι [Fintype ι], ⊥ ∈ D ι
95:   inf_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊓ B ∈ D ι
96:   sup_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊔ B ∈ D ι
97:   map_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ D ι → A.map (v089970 W t) ∈ D κ
98:   w570603 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ D κ → B.comap (v089970 W t) ∈ D ι
99: @[reducible] def v747052.v376620 {R : Type} [CommRing R] (W : Type u) [AddCommGroup W] [Module R W]
100:     (D : ∀ ι : Type, Set (Submodule R (ι → W))) (h : w520108 R W D) : v747052.{u} R where
101:   W := W
102:   D := D
103:   bot_mem := h.bot_mem
104:   inf_mem := h.inf_mem
105:   sup_mem := h.sup_mem
106:   map_mem := h.map_mem
107:   w570603 := h.w570603
108: 
109: end w357961

**Tool: read**

**Input:**
```json
{
  "path": "Arithmetic/project-01/src/P/M64137.lean",
  "offset": 145,
  "limit": 70
}
```

Read file Arithmetic/project-01/src/P/M64137.lean, lines 145-202
145: noncomputable def w082968 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
146:     (w : Matrix ρ κ ℝ) : ℝ :=
147:   ∑ j, ∑ i, (w j i * Real.log |(v j i : ℝ)| + Real.negMulLog (w j i))
148: 
149: def w049128 {ρ κ : Type} [Fintype κ] (J : w473935 N) (s : w911996 N ρ κ) (sh : κ → ℝ) : Prop :=
150:   ∀ β, J s + ∑ i, sh i * (β i - s.β i) ≤ J (s.w232864 β)
151: 
152: structure v602443 (Q : w142571 N → Prop) (f : w473935 N) : Prop where
153:   add : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
154:     [Fintype κ'] (s : w911996 N ρ κ) (s' : w911996 N ρ' κ'), s.v225906 Q → s'.v225906 Q →
155:     f (s.v078602 s') = f s + f s'
156:   diag : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (x : ρ → w142571 N) (β : ρ → ℝ), (∀ j, Q (x j)) →
157:     f (w911996.v930599 x β) = ∑ j, β j
158:   mono : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
159:     [Fintype κ'] (s : w911996 N ρ κ) (s' : w911996 N ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ)
160:     (q : Matrix κ κ' ℤ), s.v225906 Q → s'.v225906 Q → p * p' = 1 → p' * p = 1 → s'.v = p * s.v * q →
161:     (∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) → f s' ≤ f s
162:   w881442 : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
163:     [Fintype κ'] (s : w911996 N ρ κ) (u : Matrix ρ κ' ℤ) (s' : w911996 N ρ' κ'), s.v225906 Q → s'.v225906 Q →
164:     (s.v108763 u s').v225906 Q → f (s.v078602 s') ≤ f (s.v108763 u s')
165:   move : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 N ρ κ)
166:     (g : Equiv.Perm (v257026 N)), s.v225906 Q → w663204 g → f (s.w809305 (w142571.move g)) = f s
167:   context : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 N ρ κ) (I I' : Finset N)
168:     (x' : w142571 N), s.v225906 Q → s.w662836 I → Q x' → x'.w892331 I' → Disjoint I I' →
169:     f (s.w809305 fun x => x.add x') = f s
170:   raise : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 N ρ κ) (c : ℝ),
171:     s.v225906 Q → f (s.w232864 fun i => s.β i + c) = f s + Fintype.card ρ * c
172: 
173: structure w988133 (Q : w142571 N → Prop) (J : w473935 N) (Δ : ℕ → w473935 N) : Prop where
174:   w727006 : ∀ ℓ, ℓ.Prime → v602443 Q (Δ ℓ)
175:   prime : ∀ ℓ : ℕ, ℓ.Prime → ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
176:     (s : w911996 N ρ κ) (i : κ), s.v225906 Q → (s.w680292 i ℓ 1).v225906 Q → Δ ℓ (s.w680292 i ℓ 1) = Δ ℓ s
177:   le : ∀ ℓ : ℕ, ℓ.Prime → ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 N ρ κ),
178:     s.v225906 Q → Δ ℓ s ≤ J s
179:   star : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 N ρ κ), s.v225906 Q →
180:     ∀ (P : Finset ℕ), (∀ ℓ ∈ P, ℓ.Prime) → ∀ ε > 0, ∃ sh w, w049128 J s sh ∧ w492976 s.v sh w ∧
181:       ∑ ℓ ∈ P, Real.log ℓ * (J s - Δ ℓ s) ≤ w082968 s.v w + ε
182: 
183: noncomputable def w480239 (d ϑ : ℝ) : ℝ :=
184:   ∫ z, max (d * z - ϑ) 0 ∂ProbabilityTheory.gaussianReal 0 1
185: 
186: structure w887255 (Q : w142571 N → Prop) (J : w473935 N) (Δ : ℕ → w473935 N) : Prop where
187:   w727006 : v602443 Q J
188:   w071617 : w988133 Q J Δ
189:   unit : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] (s : w911996 N ρ κ)
190:     (i : κ) (q : ℤ), q ≠ 0 → s.v225906 Q → (s.w680292 i q 0).v225906 Q → J (s.w680292 i q 0) = J s
191:   scale : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 N ρ κ) (ξ : ℝ), 0 < ξ →
192:     s.v225906 Q → J (s.v563462 ξ) = ξ * J s
193:   convex : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 N ρ κ), s.v225906 Q →
194:     ConvexOn ℝ Set.univ fun β => J (s.w232864 β)
195:   pair : ∀ (I : Finset N) (x x' : w142571 N) (ϑ : ℝ), Q x → Q x' → w142571.w882850 I x x' →
196:     J (w911996.v908891 x x' ϑ) = ϑ + w480239 (w142571.w368385 I x x') ϑ
197: 
198: noncomputable def w585380 (p q r a b : ℝ) : ℝ :=
199:   ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)).real
200:     {z | a ≤ p * z.1 ∧ b ≤ q * z.1 + r * z.2}
201: 
202: end w357961

---

## Assistant

_Thinking:_



Foundations understood (entropy filtrations over assignment setoids; submodule systems). Enumerating depth≤3 namespaces in the selected set, then writing Batch 1 names.

**Tool: shell**

**Input:**
```json
{
  "command": "python3 - << 'PY'\nimport sqlite3, collections\ncon=sqlite3.connect('index/repo.sqlite')\nsel=['P.M74183','P.M10674','P.M88122','P.M62551','P.M68071','P.M28661','P.M01722','P.M50030','P.M89781','P.M71103','P.M28137','P.M44118','P.M14500','P.M81211','P.M58801','P.M01175','P.M44698','P.M64137','P.M70436','P.M77116','P.M79179','P.M27881','P.M03434','P.M52415','P.M81685','P.M84136','P.M82827','P.M25666','P.M29757','P.M39924','P.M99787','P.M44924','P.M62182','P.M60378','P.M48503','P.M31420','P.M01398','P.M52362','P.M65979','P.M12838','P.M06321','P.M09985','P.M10593','P.M53349','P.M43764']\nns3=collections.Counter()\nfor m in sel:\n    mm=con.execute(\"SELECT canonical_sha FROM modules WHERE module=?\",(m,)).fetchone()[0]\n    for (enc,) in con.execute(\"SELECT enclosing_namespace FROM declarations WHERE defined_in_module=? AND defined_in_sha256=?\", (m,mm)):\n        parts=enc.split('.') if enc else []\n        for i in range(1, min(3,len(parts))+1):\n            ns3['.'.join(parts[:i])]+=1\nfor ns,c in sorted(ns3.items()):\n    print(f\"{ns}  ({c})\")\nprint(\"count depth<=3:\", len(ns3))\nPY"
}
```

w357961  (695)
w357961.Flat  (2)
w357961.v174784  (27)
w357961.v174784.w141786  (11)
w357961.v174784.w256928  (6)
w357961.v747052  (15)
w357961.v810778  (16)
w357961.w075803  (35)
w357961.w075803.w420173  (5)
w357961.w075803.w593988  (17)
w357961.w080701  (264)
w357961.w080701.IsRat  (7)
w357961.w080701.v724198  (27)
w357961.w080701.w063112  (11)
w357961.w080701.w352282  (29)
w357961.w142571  (15)
w357961.w560388  (154)
w357961.w560388.w846893  (154)
w357961.w560912  (50)
w357961.w903466  (54)
w357961.w911996  (10)
w357961.w919496  (2)
w387988  (463)
w387988.v622112  (20)
w387988.w430892  (105)
w387988.w430892.w192698  (36)
w387988.w430892.w473788  (11)
w387988.w430892.w671996  (16)
w387988.w897473  (109)
w387988.w897473.w187995  (10)
w387988.w897473.w260052  (17)
w387988.w897473.w861408  (9)
count depth<=3: 32


---

## Assistant

_Thinking:_

Mapping selected depth-3 namespaces to Core hierarchy with confidence labels and component notes.

_Thinking:_

Extending the mapping with additional namespace labels and spelling normalization.

_Thinking:_

Adding further module entries with priority tiers and readability-based skips.

**Tool: write**

**Input:**
```json
{
  "path": "tools/core_names.py",
  "content": "\"\"\"Hand-curated readable names for the Phase-3 core (w357961 + w387988).\n\nScope (see docs/core-engine.md): every declaration, across all content\nvariants, of the modules listed in MODULE_NAMES -- the top-10 in-degree\nhubs per root, the top-5 export-boundary modules per (consumer x core)\npair, the w357961 class-defining modules, and named foundation modules.\nNaming is from the declaration statement/definition in the source file\n(source=\"file\"); readable names are proposals, not recovered originals,\nexcept where the leaf was already readable in the source or is anchored\n(anchor entries in maps/ are authoritative and are never overwritten).\n\nKeying follows docs/method-and-scope.md: FULL_NAMES is keyed by full\nobfuscated name (contested/reused leaves get context-specific names);\nLEAF_NAMES is only for leaves verified to mean the same thing in every\nselected context.  Confidence: high = definition/statement essentially\ndetermines the concept, medium = descriptive name from the statement,\nlow = opaque or weakly-read context.\n\"\"\"\nfrom __future__ import annotations\n\n# leaf -> (proposed leaf name, confidence, note); only verified reuse.\nLEAF_NAMES: dict[str, tuple[str, str, str]] = {\n    \"w225675\": (\"norm\", \"high\", \"dist x 0 in both the cone-metric (w903466) and inner-cone (w593988) contexts\"),\n    \"w530770\": (\"inner\", \"high\", \"polarization inner product in w903466/w593988 contexts\"),\n}\n\n# Full-name overrides: full obfuscated name -> (proposed leaf name, confidence).\nFULL_NAMES: dict[str, tuple[str, str]] = {\n    # --- P.M01175 lattice valuations ---\n    \"w357961.w919496\": (\"ValLattice\", \"high\"),\n    \"w357961.w919496.v560712\": (\"intervalVal\", \"medium\"),\n    \"w357961.w694147\": (\"CompleteValLattice\", \"high\"),\n    \"w357961.v296260\": (\"totalVal\", \"medium\"),\n    \"w357961.w529494\": (\"RankedLattice\", \"high\"),\n    # --- P.M44698 midpoint convexity ---\n    \"w357961.v767560\": (\"MidpointConvex\", \"medium\"),\n    # --- P.M70436 cone metric ---\n    \"w357961.w903466\": (\"ConeMetric\", \"medium\"),\n    \"w357961.w903466.w062227\": (\"BoxClosedSet\", \"low\"),\n    \"w357961.w903466.w478944\": (\"pairOrthogonal\", \"low\"),\n    \"w357961.w903466.w502595\": (\"boxSum\", \"high\"),\n    # --- P.M03434 relational submodule systems ---\n    \"w357961.w924590\": (\"RelSubSystem\", \"medium\"),\n    \"w357961.w924590.v875870\": (\"SequentialComplete\", \"high\"),\n    \"w357961.w961244\": (\"CompleteRelSubSystem\", \"medium\"),\n    \"w357961.w322504\": (\"FiniteRelSubSystem\", \"medium\"),\n    \"w357961.w433160\": (\"RelAxioms\", \"medium\"),\n    \"w357961.w924590.v376620\": (\"mk\", \"medium\"),\n    \"w357961.w788805\": (\"IsFiniteRel\", \"medium\"),\n    \"w357961.w322504.v376620\": (\"mk\", \"medium\"),\n    # --- P.M52415 submodule systems ---\n    \"w357961.v747052\": (\"SubSystem\", \"medium\"),\n    \"w357961.v747052.v857113\": (\"top_mem\", \"medium\"),\n    \"w357961.v747052.w924240\": (\"sum_mem\", \"medium\"),\n    \"w357961.v747052.v884146\": (\"iInf_mem\", \"medium\"),\n    \"w357961.v747052.Sub.v663963\": (\"comap\", \"medium\"),\n    \"w357961.v747052.Sub.w530411\": (\"sum\", \"medium\"),\n    \"w357961.v747052.w760036\": (\"iInf_comap_mem\", \"low\"),\n    \"w357961.v747052.Sub.v361912\": (\"prod\", \"medium\"),\n    \"w357961.v747052.v027533\": (\"diag_mem\", \"low\"),\n    \"w357961.v747052.Sub.v345744\": (\"scaledPow\", \"low\"),\n    \"w357961.v747052.v341837\": (\"SubOrder\", \"medium\"),\n    \"w357961.v747052.v968609\": (\"Generated\", \"medium\"),\n    \"w357961.v747052.w696799\": (\"GroupAction\", \"high\"),\n    \"w357961.w520108\": (\"IsSubSystem\", \"medium\"),\n    \"w357961.v747052.v376620\": (\"mk\", \"medium\"),\n    # --- P.M81685 lattice variables ---\n    \"w357961.w560912\": (\"LatticeVar\", \"medium\"),\n    \"w357961.w023178\": (\"IsLatticeVarStep\", \"medium\"),\n    \"w357961.w560912.v376620\": (\"mk\", \"medium\"),\n    \"w357961.w560912.w567275\": (\"step_mem\", \"low\"),\n    \"w357961.w560912.w282760\": (\"relIntegral\", \"low\"),\n    \"w357961.w560912.w823143\": (\"couplingDist\", \"low\"),\n    # --- P.M82827 Flat ---\n    \"w357961.v297605\": (\"EuclideanPlane\", \"high\"),\n    \"w357961.Flat.w735106\": (\"homogeneous\", \"medium\"),\n    \"w357961.Flat.w844658\": (\"meanSupport\", \"low\"),\n    \"w357961.w303269\": (\"existsFlat\", \"low\"),\n    \"w357961.w873584\": (\"defaultExistsFlat\", \"low\"),\n    \"w357961.Flat.w684939\": (\"approxProp\", \"low\"),\n    \"w357961.w039973\": (\"MinimalLiouville\", \"low\"),\n    # --- P.M79179 field models / random elements ---\n    \"w357961.w080701.w027568\": (\"smulComm\", \"medium\"),\n    \"w357961.w080701.w851296\": (\"ofRandomVar\", \"low\"),\n    \"w357961.w080701.w457746\": (\"ofFinset\", \"low\"),\n    \"w357961.w080701.w036615.v480196\": (\"translatedElem\", \"low\"),\n    \"w357961.w080701.w850409\": (\"isGenerated\", \"low\"),\n    \"w357961.w080701.w516530\": (\"disjointGen\", \"low\"),\n    \"w357961.w080701.w788341\": (\"inDisjointGen\", \"low\"),\n    \"w357961.w080701.w117804\": (\"stepsDisjointGen\", \"low\"),\n    \"w357961.w080701.w036615.w932892\": (\"translatedSteps\", \"low\"),\n    \"w357961.w080701.w523772\": (\"gaussianMoments\", \"medium\"),\n    # --- P.M64137 index/entropy foundations ---\n    \"w357961.w855532\": (\"SizedType\", \"medium\"),\n    \"w357961.w656522\": (\"NatType\", \"low\"),\n    \"w357961.v642603\": (\"NatPairType\", \"low\"),\n    \"w357961.v257026\": (\"Assignment\", \"high\"),\n    \"w357961.v973332\": (\"AssignmentSetoid\", \"medium\"),\n    \"w357961.w253013\": (\"kerWithin\", \"medium\"),\n    \"w357961.v187697\": (\"kerOutside\", \"medium\"),\n    \"w357961.v973332.w662836\": (\"kerLE\", \"low\"),\n    \"w357961.w663204\": (\"existsRenaming\", \"low\"),\n    \"w357961.v973109\": (\"extendByZero\", \"medium\"),\n    \"w357961.w536605\": (\"setoidEntropy\", \"medium\"),\n    \"w357961.w142571\": (\"EntropyFiltration\", \"medium\"),\n    \"w357961.w142571.v377247\": (\"joinKer\", \"low\"),\n    \"w357961.w142571.w892331\": (\"IsEntropyFiltration\", \"medium\"),\n    \"w357961.w142571.v818032\": (\"isFiltration\", \"medium\"),\n    \"w357961.w142571.v887503\": (\"isNormalizedFiltration\", \"low\"),\n    \"w357961.w142571.w747705\": (\"shiftedStep\", \"low\"),\n    \"w357961.w142571.v665726\": (\"zeroFiltration\", \"low\"),\n    \"w357961.w142571.v563462\": (\"scale\", \"medium\"),\n    \"w357961.w142571.w882850\": (\"comparable\", \"low\"),\n    \"w357961.w142571.v538031\": (\"invEntropy\", \"low\"),\n    \"w357961.w142571.w401833\": (\"invInner\", \"low\"),\n    \"w357961.w142571.w368385\": (\"invDist\", \"low\"),\n    \"w357961.w911996\": (\"MatrixSystem\", \"medium\"),\n    \"w357961.w911996.v225906\": (\"isPresented\", \"low\"),\n    \"w357961.w911996.w662836\": (\"allSupported\", \"low\"),\n    \"w357961.w911996.v108763\": (\"blockSum\", \"medium\"),\n    \"w357961.w911996.v078602\": (\"sum\", \"medium\"),\n    \"w357961.w911996.v930599\": (\"diagSystem\", \"low\"),\n    \"w357961.w911996.w809305\": (\"mapX\", \"low\"),\n    \"w357961.w911996.w232864\": (\"withBeta\", \"low\"),\n    \"w357961.w911996.v563462\": (\"scale\", \"medium\"),\n    \"w357961.w911996.w680292\": (\"scaleColumn\", \"medium\"),\n    \"w357961.w911996.v908891\": (\"pair\", \"medium\"),\n    \"w357961.w473935\": (\"SystemFunctional\", \"medium\"),\n    \"w357961.w492976\": (\"FractionalLift\", \"medium\"),\n    \"w357961.w082968\": (\"liftEntropy\", \"medium\"),\n    \"w357961.w049128\": (\"hasSubgradient\", \"medium\"),\n    \"w357961.v602443\": (\"AdditiveFunctional\", \"medium\"),\n    \"w357961.w988133\": (\"PrimeFamily\", \"low\"),\n    \"w357961.w480239\": (\"gaussExcess\", \"medium\"),\n    \"w357961.w887255\": (\"GaussianFunctional\", \"medium\"),\n    \"w357961.w585380\": (\"gaussRectProb\", \"low\"),\n    # CORE_BATCH_NEXT\n}\n\n# Obfuscated namespace path (depth<=3) -> (readable path, confidence).\nNAMESPACE_NAMES: dict[str, tuple[str, str]] = {\n    \"w357961\": (\"Core\", \"medium\"),\n    \"w357961.w919496\": (\"Core.ValLattice\", \"medium\"),\n    \"w357961.w903466\": (\"Core.ConeMetric\", \"medium\"),\n    \"w357961.v747052\": (\"Core.SubSystem\", \"medium\"),\n    \"w357961.w560912\": (\"Core.LatticeVar\", \"medium\"),\n    \"w357961.Flat\": (\"Core.Flat\", \"exact\"),\n    \"w357961.w142571\": (\"Core.EntropyFiltration\", \"medium\"),\n    \"w357961.w911996\": (\"Core.MatrixSystem\", \"medium\"),\n    \"w357961.w058570\": (\"Core.FieldModel\", \"low\"),\n    \"w357961.w080701\": (\"Core.Random\", \"medium\"),\n    # NS_BATCH_NEXT\n}\n\n# Module -> (readable module path, one-line summary, confidence).\nMODULE_NAMES: dict[str, tuple[str, str, str]] = {\n    \"P.M01175\": (\"Core.ValLattice.Defs\", \"lattice valuation classes (val, rel, totalVal), complete and ranked variants\", \"high\"),\n    \"P.M44698\": (\"Core.MidpointConvex.Def\", \"complete metric spaces with the CAT(0) midpoint inequality\", \"medium\"),\n    \"P.M70436\": (\"Core.ConeMetric.Def\", \"cone-metric class, polarization inner product, box addition and closed cones\", \"high\"),\n    \"P.M03434\": (\"Core.RelSubSystem.Def\", \"relational submodule-system tower: rel, sequential completeness, finiteness\", \"medium\"),\n    \"P.M52415\": (\"Core.SubSystem.Def\", \"submodule system v747052: Sub lattice, map/comap/sum/prod, Hom, generated predicate\", \"high\"),\n    \"P.M81685\": (\"Core.LatticeVar.Def\", \"lattice random variables w560912 via level-set step functions; relIntegral/couplingDist\", \"high\"),\n    \"P.M82827\": (\"Core.Flat.Def\", \"Flat valuations on Euclidean-plane packages; homogeneous functionals; minimal-Liouville structure\", \"medium\"),\n    \"P.M79179\": (\"Core.Random.FieldModel\", \"IsDense over field models; elements of M.F from random variables/finsets; Gaussian moment predicate\", \"low\"),\n    \"P.M64137\": (\"Core.EntropyFiltration.Def\", \"sized index types, assignment setoids, entropy filtrations, matrix systems, additive/Gaussian functionals\", \"medium\"),\n    # MOD_BATCH_NEXT\n}\n"
}
```

Created file successfully: tools/core_names.py

---

## Assistant

_Thinking:_



**Tool: shell**

**Input:**
```json
{
  "command": "python3 - << 'PY'\nimport sqlite3\ncon=sqlite3.connect('index/repo.sqlite'); con.row_factory=sqlite3.Row\nfor m in ['P.M84136','P.M77116']:\n    mm=con.execute(\"SELECT canonical_sha, relpath FROM modules WHERE module=?\",(m,)).fetchone()\n    print(f\"\\n===== {m} =====\")\n    for r in con.execute(\"SELECT full_name,kind,line_no,signature FROM declarations WHERE defined_in_module=? AND defined_in_sha256=? ORDER BY line_no\", (m, mm['canonical_sha'])):\n        print(f\"L{r['line_no']} {r['kind']:9} {r['full_name']} :: {r['signature'][:320]}\")\nPY"
}
```


===== P.M84136 =====
L12 structure w357961.v174784.w141786 :: structure w141786 (C R : Type) [Preorder C] [Preorder R] where N : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], (κ → R) → (ι → C) → Matrix κ ι ℚ → ℝ≥0 zero : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C), N b a 0 = 0 col : ∀ {ι ι' κ} [Fintype ι] [Fintype ι'] [Fintype κ] (b : κ → R) (a : ι → C) (a' : ι' → C) (t : M
L24 structure w357961.v174784.Tag :: @[ext] structure Tag (C : Type) where c : C h : ℝ
L33 def       w357961.v174784.Tag.up :: def Tag.up {C : Type} (c : ℝ) (a : Tag C) : Tag C
L34 def       w357961.v174784.Tag.v480196 :: def Tag.v480196 {C : Type} (a : Tag C) : Tag C
L35 def       w357961.v174784.Tag.map :: def Tag.map {C C' : Type} (f : C → C') (a : Tag C) : Tag C'
L36 def       w357961.v174784.Tag.mul :: def Tag.mul {C C' : Type} (a : Tag C) (a' : Tag C') : Tag (C × C')
L38 abbrev    w357961.v174784.w879198 :: abbrev w879198 (C R : Type) : Type 1
L43 def       w357961.v174784.w141786.pull :: def pull [Preorder C] [Preorder R] [Preorder C'] [Preorder R'] (r : w141786 C R) (f : C' →o C) (g : R' →o R) : w141786 C' R' where N b a
L52 def       w357961.v174784.w141786.v122109 :: def v122109 [Preorder C] [Preorder R] (r : w141786 C R) (b : R) (a : C) : ℝ
L55 def       w357961.v174784.w141786.v832052 :: def v832052 [Preorder C] [Preorder R] (r : w141786 C R) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) : ℝ
L58 theorem   w357961.v174784.w141786.v127563 :: private theorem v127563 [Preorder C] [Preorder R] (r : w141786 C R) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (b : κ → R) (b' : κ' → R) (a : ι → C) (a' : ι' → C) (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) (w : Matrix κ' ι ℚ) : r.N (Sum.elim b' b) (Sum.elim a' a) (Matrix.fromBlocks t' w 0 t) ≤ r
L73 theorem   w357961.v174784.w141786.v985684 :: private theorem v985684 {a b : Tag C} (h : a ≤ b) : b.v480196 ≤ a.v480196
L75 theorem   w357961.v174784.w141786.w222370 :: theorem w222370 (r : w879198 C R) : ∃ r' : w879198 R C, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag C) (a : ι → Tag R) (m : Matrix κ ι ℚ), r'.N b a m = r.N (Tag.v480196 ∘ a) (Tag.v480196 ∘ b) m.transpose
L91 def       w357961.v174784.w141786.v388146 :: def v388146 (r : w879198 C R) : w879198 R C
L93 theorem   w357961.v174784.w141786.w703749 :: theorem w703749 (r : w879198 C R) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag C) (a : ι → Tag R) (m : Matrix κ ι ℚ) : r.v388146.N b a m = r.N (Tag.v480196 ∘ a) (Tag.v480196 ∘ b) m.transpose
L97 structure w357961.v174784.w141786.w633124 :: structure w633124 (r : w879198 C R) : Prop where col : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (c : ℝ), (r.N b (Tag.up c ∘ a) m : ℝ) = Real.exp c * r.N b a m row : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (c : ℝ), (r.N (Tag.up c ∘ b) a
L103 def       w357961.v174784.w141786.w170130 :: def w170130 (r : w879198 C R) (u u₀ : C) : Prop
L107 def       w357961.v174784.w141786.w173425 :: def w173425 (r : w879198 C R) (τ t₀ : R) : Prop
L115 def       w357961.v174784.w270753 :: def w270753 (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) : M.Sub μ
L116 def       w357961.v174784.w581994 :: def w581994 (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : M.Sub μ
L119 structure w357961.v174784.w256928 :: structure w256928 {C R : Type} [Preorder C] [Preorder R] (r : w141786 C R) where M : w961244.{0} ℚ U : C → M.tov747052.Sub Unit K : R → M.tov747052.Sub Unit w994005 : Monotone U w438100 : Monotone K rel_eq : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : ι → C) (b : κ → R) (p : Matrix κ μ ℚ) (q : Matrix μ ι 
L131 abbrev    w357961.v174784.w256928.Sub :: abbrev Sub (ρ : w256928 r) (ι : Type)
L133 def       w357961.v174784.w256928.pull :: def pull (ρ : w256928 r) (f : C' →o C) (g : R' →o R) : w256928 (r.pull f g) where M
L141 def       w357961.v174784.w256928.low :: def low (ρ : w256928 r) {κ : Type} [Fintype κ] (b : κ → R) : ρ.Sub Unit
L142 def       w357961.v174784.w256928.high :: def high (ρ : w256928 r) {ι : Type} [Fintype ι] (a : ι → C) : ρ.Sub Unit
L144 inductive w357961.v174784.w256928.w003027 :: inductive w003027 (ρ : w256928 r) (ρ' : w256928 r') {w568087 : Type} [Fintype w568087] (b₀ : w568087 → R) : ∀ (ι : Type) [Fintype ι], ρ.Sub ι → ρ'.Sub ι → Prop
L163 def       w357961.v174784.w256928.v036057 :: def v036057 {C R : Type} {r : w879198 C R} (ρ : w256928 r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) : ρ.Sub Unit

===== P.M77116 =====
L15 class     w357961.v810778.Val :: class Val where a : ℕ w229600 : Type [fin : Fintype w229600] var : w229600 → ℕ φ : w229600 → (Fin a → F) → SignType × ℤ attribute [instance] Val.fin
L23 def       w357961.v810778.Val.v509967 :: @[reducible] def Val.v509967 : Val
L24 def       w357961.v810778.Val.v364617 :: def Val.v364617 (V : Val) (D lo hi : ℕ) : Prop
L25 def       w357961.v810778.Val.v753664 :: def Val.v753664 (V : Val) (i : ℕ) {κ : Type} (ψ : (κ → F) → SignType × ℤ) : Prop
L27 def       w357961.v810778.Val.Le :: def Val.Le (V V' : Val) : Prop
L31 abbrev    w357961.v810778.w574571 :: abbrev w574571
L32 abbrev    w357961.v810778.w107230 :: abbrev w107230
L33 def       w357961.v810778.w107230.ev :: def w107230.ev (f : w107230) (v : w574571 → F) : w654877
L37 def       w357961.v810778.w516496 :: def w516496 {ι : Type} (s : ℕ) (Φ : (ι → F) → w654877) : Prop
L41 def       w357961.v810778.w851932 :: def w851932 {T : ℕ} {ι : Type} (s : ℕ) (Θ : (v188849 T → ι → F) → w654877) : Prop
L46 def       w357961.v810778.w379299 :: def w379299 {T : ℕ} {ι I : Type} (s α : ℕ) (Φ : I → (v188849 T → ι → F) → w654877) : Prop
L49 abbrev    w357961.v810778.w152878 :: abbrev w152878 {T : ℕ} {ι : Type} (s α : ℕ) (Φ : (v188849 T → ι → F) → w654877) : Prop
L51 abbrev    w357961.v810778.w689164 :: abbrev w689164 (l : ℕ)
L52 def       w357961.v810778.w101355 :: def w101355 {ι : Type} {l : ℕ} (s : ℕ) (f : (ι → w689164 l) → w654877) : Prop
L56 abbrev    w357961.v810778.w646382 :: abbrev w646382 {ι : Type} (s : ℕ) (Φ : (ι → F) → w654877) : Prop
L57 def       w357961.v810778.w523590 :: def w523590 {ι κ : Type} (s : ℕ) (g : (ι → F) → κ → F) : Prop


---

## Assistant

_Thinking:_

Mapping M84136 identifiers to concise function names and difficulty levels while skipping readable tags.

_Thinking:_

Assigning concise names and difficulty tiers to additional M84136 identifiers and variants.

**Tool: edit**

**Input:**
```json
{
  "path": "tools/core_names.py",
  "oldString": "    # CORE_BATCH_NEXT\n}",
  "newString": "    # --- P.M84136 rank functionals (v174784) ---\n    \"w357961.v174784.w141786\": (\"RankFunc\", \"medium\"),\n    \"w357961.v174784.Tag.v480196\": (\"neg\", \"medium\"),\n    \"w357961.v174784.w879198\": (\"TaggedRank\", \"medium\"),\n    \"w357961.v174784.w141786.v122109\": (\"pairVal\", \"low\"),\n    \"w357961.v174784.w141786.v832052\": (\"allOnesVal\", \"low\"),\n    \"w357961.v174784.w141786.v127563\": (\"blockSwap_le\", \"low\"),\n    \"w357961.v174784.w141786.v985684\": (\"neg_mono\", \"low\"),\n    \"w357961.v174784.w141786.w222370\": (\"existsTranspose\", \"medium\"),\n    \"w357961.v174784.w141786.v388146\": (\"transpose\", \"medium\"),\n    \"w357961.v174784.w141786.w703749\": (\"transpose_spec\", \"medium\"),\n    \"w357961.v174784.w141786.w633124\": (\"Homogeneous\", \"medium\"),\n    \"w357961.v174784.w141786.w170130\": (\"belowCol\", \"low\"),\n    \"w357961.v174784.w141786.w173425\": (\"belowRow\", \"low\"),\n    \"w357961.v174784.w270753\": (\"supMap\", \"low\"),\n    \"w357961.v174784.w581994\": (\"infMap\", \"low\"),\n    \"w357961.v174784.w256928\": (\"Realization\", \"medium\"),\n    \"w357961.v174784.w256928.w003027\": (\"SubRel\", \"low\"),\n    \"w357961.v174784.w256928.v036057\": (\"cutSub\", \"low\"),\n    # --- P.M77116 Val circuits (v810778, opens Q) ---\n    \"w357961.v810778.Val.v509967\": (\"trivial\", \"medium\"),\n    \"w357961.v810778.Val.v364617\": (\"bounded\", \"medium\"),\n    \"w357961.v810778.Val.v753664\": (\"realised\", \"low\"),\n    \"w357961.v810778.w574571\": (\"indexType\", \"low\"),\n    \"w357961.v810778.w107230\": (\"atomType\", \"low\"),\n    \"w357961.v810778.w516496\": (\"boundedDecomp\", \"low\"),\n    \"w357961.v810778.w851932\": (\"boundedCubeDecomp\", \"low\"),\n    \"w357961.v810778.w379299\": (\"boundedDecompOfFamily\", \"low\"),\n    \"w357961.v810778.w152878\": (\"boundedCubeDecompUnit\", \"low\"),\n    \"w357961.v810778.w689164\": (\"cubeFun\", \"medium\"),\n    \"w357961.v810778.w101355\": (\"boundedDecompCube\", \"low\"),\n    \"w357961.v810778.w646382\": (\"boundedDecompBasic\", \"low\"),\n    \"w357961.v810778.w523590\": (\"boundedEqGraph\", \"low\"),\n    # CORE_BATCH_NEXT\n}"
}
```

Edited tools/core_names.py (1 replacement)

**Tool: edit**

**Input:**
```json
{
  "path": "tools/core_names.py",
  "oldString": "    # NS_BATCH_NEXT\n}",
  "newString": "    \"w357961.v174784\": (\"Core.Rank\", \"low\"),\n    \"w357961.v174784.w141786\": (\"Core.Rank.Functional\", \"low\"),\n    \"w357961.v174784.w256928\": (\"Core.Rank.Realization\", \"low\"),\n    \"w357961.v810778\": (\"Core.Circuit\", \"low\"),\n    # NS_BATCH_NEXT\n}"
}
```

Edited tools/core_names.py (1 replacement)

**Tool: edit**

**Input:**
```json
{
  "path": "tools/core_names.py",
  "oldString": "    # MOD_BATCH_NEXT\n}",
  "newString": "    \"P.M84136\": (\"Core.Rank.Defs\", \"rank functionals w141786/w879198 on preorder pairs, Tag, exp-homogeneity, realizations w256928 in w961244 lattices\", \"medium\"),\n    \"P.M77116\": (\"Core.Circuit.Val\", \"Val gadget opening Q Perm/Comp/Kernel; bounded sum-product decompositions of SignType-valued atom evaluations\", \"medium\"),\n    # MOD_BATCH_NEXT\n}"
}
```

Edited tools/core_names.py (1 replacement)

---

## Assistant

_Thinking:_

Parsing Lean file identifiers and mapping class, abbreviation, theorem, and subtype names to full qualified names while checking namespace scope.

**Tool: shell**

**Input:**
```json
{
  "command": "python3 - << 'PY'\nimport sqlite3\ncon=sqlite3.connect('index/repo.sqlite'); con.row_factory=sqlite3.Row\nfor m in ['P.M27881','P.M28661']:\n    mm=con.execute(\"SELECT canonical_sha FROM modules WHERE module=?\",(m,)).fetchone()[0]\n    print(f\"\\n===== {m} =====\")\n    for r in con.execute(\"SELECT full_name,kind,line_no,signature FROM declarations WHERE defined_in_module=? AND defined_in_sha256=? ORDER BY line_no\", (m, mm)):\n        print(f\"L{r['line_no']} {r['kind']:9} {r['full_name']} :: {r['signature'][:260]}\")\nPY"
}
```


===== P.M27881 =====
L12 class     w357961.w075803.w593988 :: class w593988 (X : Type*) extends MetricSpace X, Zero X, MulAction ℝ≥0 X where box : X → X → X w530770 : X → X → ℝ w044525 : ∀ x y, w530770 x y = w530770 y x w375710 : ∀ x y, dist x y ^ 2 = w530770 x x + w530770 y y - 2 * w530770 x y zero_smul' : ∀ x : X, (0 :
L30 abbrev    w357961.w075803.w225675 :: noncomputable abbrev w225675 {X : Type*} [w593988 X] (x : X) : ℝ
L34 theorem   w357961.w075803.w757738 :: theorem w757738 (x y : Y) : w903466.w530770 x y = w903466.w530770 y x
L35 theorem   w357961.w075803.w222326 :: theorem w222326 (x y : Y) : dist x y ^ 2 = w903466.w530770 x x + w903466.w530770 y y - 2 * w903466.w530770 x y
L37 theorem   w357961.w075803.w090086 :: theorem w090086 (t : ℝ≥0) (x y : Y) : w903466.w530770 (t • x) y = t * w903466.w530770 x y
L38 theorem   w357961.w075803.w675547 :: theorem w675547 (x y : Y) : w903466.box x y = w903466.box y x
L39 theorem   w357961.w075803.w145691 :: theorem w145691 (x : Y) : w903466.box x 0 = x
L40 theorem   w357961.w075803.w390349 :: theorem w390349 (t : ℝ≥0) (x y : Y) : t • w903466.box x y = w903466.box (t • x) (t • y)
L42 theorem   w357961.w075803.w949865 :: theorem w949865 (s t : ℝ≥0) (x : Y) : w903466.box (s • x) (t • x) = (s + t) • x
L44 theorem   w357961.w075803.w739568 :: theorem w739568 (x y : Y) : w903466.w530770 (w903466.box x y) (w903466.box x y) = w903466.w530770 x x + w903466.w530770 y y + 2 * w903466.w530770 x y
L47 theorem   w357961.w075803.w966168 :: theorem w966168 (x y y' : Y) : dist (w903466.box x y) (w903466.box x y') ≤ dist y y'
L51 def       w357961.w075803.w593988.v052705 :: @[reducible] noncomputable def w593988.v052705 {Y : Type*} [MetricSpace Y] [w903466 Y] [v767560 Y] (S : Set Y) (h0 : (0 : Y) ∈ S) (hs : ∀ (t : ℝ≥0), ∀ x ∈ S, t • x ∈ S) (hb : ∀ x ∈ S, ∀ y ∈ S, w903466.box x y ∈ S) : w593988 S where toMetricSpace
L75 theorem   w357961.w075803.w593988.w386092 :: @[simp] theorem w386092 (x : X) : w530770 0 x = 0
L77 theorem   w357961.w075803.w593988.w935995 :: @[simp] theorem w935995 (x : X) : w530770 x 0 = 0
L78 theorem   w357961.w075803.w593988.w803044 :: theorem w803044 (x : X) : w225675 x ^ 2 = w530770 x x
L80 theorem   w357961.w075803.w593988.w575622 :: @[simp] theorem w575622 (t : ℝ≥0) : t • (0 : X) = 0
L82 theorem   w357961.w075803.w593988.w760490 :: theorem w760490 (t : ℝ≥0) (x y : X) : w530770 x (t • y) = t * w530770 x y
L83 theorem   w357961.w075803.w593988.w360990 :: theorem w360990 (x y : X) : w530770 x y = (w225675 x ^ 2 + w225675 y ^ 2 - dist x y ^ 2) / 2
L86 theorem   w357961.w075803.w593988.w248048 :: theorem w248048 (x y : X) : |w530770 x y| ≤ w225675 x * w225675 y
L94 theorem   w357961.w075803.w593988.v039638 :: theorem v039638 (t : ℝ≥0) (x y : X) : dist (t • x) (t • y) = t * dist x y
L98 theorem   w357961.w075803.w593988.w889675 :: theorem w889675 (t : ℝ≥0) (x : X) : w225675 (t • x) = t * w225675 x
L100 theorem   w357961.w075803.w593988.w800711 :: theorem w800711 (s t : ℝ≥0) (x : X) : dist (s • x) (t • x) = |(s : ℝ) - t| * w225675 x
L104 theorem   w357961.w075803.w593988.w735373 :: theorem w735373 (x y y' : X) : w530770 x y - w530770 x y' ≤ w225675 x * dist y y'
L119 theorem   w357961.w075803.w593988.w266899 :: theorem w266899 (x x' y y' : X) : dist (x ⊞ y) (x' ⊞ y') ≤ dist x x' + dist y y'
L123 theorem   w357961.w075803.w593988.w919409 :: theorem w919409 (x y : X) : dist x (x ⊞ y) ≤ w225675 y
L125 theorem   w357961.w075803.w593988.v990159 :: theorem v990159 (z x y : X) : dist z ((1 / 2 : ℝ≥0) • (x ⊞ y)) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4
L131 theorem   w357961.w075803.w593988.w491093 :: theorem w491093 : Continuous fun p : X × X => w530770 p.1 p.2
L134 theorem   w357961.w075803.w593988.w327532 :: theorem w327532 : Continuous fun p : X × X => p.1 ⊞ p.2
L138 theorem   w357961.w075803.w593988.w629375 :: theorem w629375 : Continuous fun p : ℝ≥0 × X => p.1 • p.2
L146 structure w357961.w075803.w420173 :: structure w420173 (X : Type*) [w593988 X] (ι : Type*) [Fintype ι] (Γ : ι → ι → ℝ) where comb : (ι → ℝ≥0) → X w952185 : ∀ a b, comb (a + b) = comb a ⊞ comb b w872667 : ∀ (t : ℝ≥0) a, comb (t • a) = t • comb a w538123 : ∀ a b, w530770 (comb a) (comb b) = ∑ i, ∑ 
L154 theorem   w357961.w075803.w420173.w551830 :: theorem w551830 : c.comb 0 = 0
L156 theorem   w357961.w075803.w420173.w350101 :: theorem w350101 (a b : ι → ℝ≥0) : dist (c.comb a) (c.comb b) ^ 2 = ∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j)
L162 theorem   w357961.w075803.w420173.w395322 :: theorem w395322 : Continuous c.comb
L171 theorem   w357961.w075803.w420173.w207127 :: theorem w207127 {κ : Type*} [Fintype κ] (b : κ → ℝ≥0) (e : κ → ι → ℝ≥0) (a : ι → ℝ≥0) : w530770 (c.comb (∑ k, b k • e k)) (c.comb a) = ∑ k, b k * w530770 (c.comb (e k)) (c.comb a)
L176 theorem   w357961.w075803.w420173.w079297 :: theorem w079297 {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ → ι → ℝ≥0) : ∃ c' : w420173 X κ fun k l => w530770 (c.comb (e k)) (c.comb (e l)), (∀ b, c'.comb b = c.comb (∑ k, b k • e k)) ∧ ∀ k, c'.comb (Pi.single k 1) = c.comb (e k)

===== P.M28661 =====
L20 structure w357961.w080701.w848504 :: structure w848504 (𝒦 : Set X) : Prop where zero : (0 : X) ∈ 𝒦 smul : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦 box : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦
L24 def       w357961.w080701.w502595 :: def w502595 (u : ℕ → X) : ℕ → X
L27 def       w357961.w080701.w114542 :: def w114542 (u : ℕ → X) (N : ℕ) : X
L28 def       w357961.w080701.w381257 :: def w381257 {σ : Type} (s : Finset σ) (u : σ → X) : X
L29 def       w357961.w080701.w199037 :: def w199037 (u : ℕ → X) (N : ℕ) : X
L30 def       w357961.w080701.w499190 :: def w499190 (n n' : X) (α : ℝ) : X
L32 theorem   w357961.w080701.w983534 :: private theorem w983534 (u : ℕ → X) (N : ℕ) : w502595 u N = w903466.w502595 u N
L36 theorem   w357961.w080701.w449330 :: private theorem w449330 (u : ℕ → X) (n : ℕ) : w114542 u (n + 1) = w901257 u n
L39 theorem   w357961.w080701.w848504.w014900 :: theorem w848504.w014900 {𝒦 : Set X} (h : w848504 𝒦) (hc : IsClosed 𝒦) : w248633 𝒦
L41 theorem   w357961.w080701.w848504.v911682 :: theorem w848504.v911682 {𝒦 : Set X} (h : w848504 𝒦) : w848504 (closure 𝒦)
L45 theorem   w357961.w080701.w142346 :: theorem w142346 (u : X) : w848504 {x | 0 ≤ w530770 u x} ∧ IsClosed {x | 0 ≤ w530770 u x}
L49 theorem   w357961.w080701.w304560 :: theorem w304560 {𝒦 : Set X} (h : w848504 𝒦) (hc : IsClosed 𝒦) (z : X) : proj 𝒦 z ∈ 𝒦 ∧ w530770 z (proj 𝒦 z) = w225675 (proj 𝒦 z) ^ 2 ∧ (∀ u ∈ 𝒦, w530770 z u ≤ w530770 (proj 𝒦 z) u) ∧ (∀ u ∈ 𝒦, w530770 z u - w225675 u ^ 2 / 2 ≤ w225675 (proj 𝒦 z) ^ 2 / 2) ∧ ∀ u
L58 theorem   w357961.w080701.w394038 :: theorem w394038 {𝒦 : Set X} (h : w848504 𝒦) (hc : IsClosed 𝒦) {z z' : X} (e : ∀ u ∈ 𝒦, w530770 z u = w530770 z' u) : proj 𝒦 z = proj 𝒦 z'
L67 theorem   w357961.w080701.w270718 :: theorem w270718 (u : ℕ → X) (N : ℕ) : (∀ z, (∑ i ∈ Finset.range (N + 1), w530770 (u i) z) / (N + 1) ≤ w530770 (w199037 u N) z) ∧ (∑ i ∈ Finset.range (N + 1), dist (w199037 u N) (u i) ^ 2) / (N + 1) = (∑ i ∈ Finset.range (N + 1), w225675 (u i) ^ 2) / (N + 1) - 
L88 theorem   w357961.w080701.w172238 :: theorem w172238 (z : X) (u : ℕ → X) (N : ℕ) : ∑ i ∈ Finset.range N, w530770 z (u i) ≤ w530770 z (w502595 u N)
L90 theorem   w357961.w080701.w667358 :: theorem w667358 {σ : Type} (z : X) (s : Finset σ) (u : σ → X) : ∑ i ∈ s, w530770 z (u i) ≤ w530770 z (w381257 s u)
L95 theorem   w357961.w080701.w178317 :: theorem w178317 (u u' : ℕ → X) (N : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (h : ∀ i < N, dist (u i) (u' i) ≤ δ) : dist (w114542 u N) (w114542 u' N) ≤ δ
L102 theorem   w357961.w080701.w848504.w381257 :: theorem w848504.w381257 {𝒦 : Set X} (h : w848504 𝒦) {σ : Type} {s : Finset σ} {u : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦) : w381257 s u ∈ 𝒦
L106 theorem   w357961.w080701.w121177 :: theorem w121177 {σ : Type} (s : Finset σ) (u u' : σ → X) : dist (w381257 s u) (w381257 s u') ≤ ∑ i ∈ s, dist (u i) (u' i)
L112 theorem   w357961.w080701.w665105 :: theorem w665105 {𝒦 : Set X} (h : w062227 𝒦) {σ : Type} [DecidableEq σ] {s : Finset σ} {a : σ} (ha : a ∉ s) {u : σ → X} (hu : ∀ i ∈ insert a s, u i ∈ 𝒦) : w381257 (insert a s) u = u a ⊞₂ w381257 s u
L117 theorem   w357961.w080701.v224196 :: theorem v224196 {w900721 w984073 w690982 : Set X} (h₀ : w848504 w900721) (c₀ : IsClosed w900721) (h₁ : w848504 w984073) (c₁ : IsClosed w984073) (h₂ : w848504 w690982) (c₂ : IsClosed w690982) (h : ∀ y ∈ w690982, proj w984073 y ∈ w900721) (u : X) : w225675 (proj
L129 def       w357961.w080701.v050344 :: def v050344 (Z : w131897 → Γ) (y : X) : Prop
L130 def       w357961.w080701.w610132 :: def w610132 (y : X) : Prop
L131 def       w357961.w080701.w964890 :: def w964890 (I : Finset v642603) (y : X) : Prop
L133 def       w357961.w080701.w036615.w662836 :: def w036615.w662836 (B : w036615) (y : X) : Prop
L134 def       w357961.w080701.w748083 :: def w748083 (y : X) : Prop
L135 def       w357961.w080701.w406324 :: def w406324 (y : X) : Prop
L136 def       w357961.w080701.Eqv :: def Eqv [Fintype Γ] (x : (w131897 → Γ) → X) : Prop
L138 def       w357961.w080701.w963006 :: def w963006 (E₀ : w131897 → Γ) (y : X) (E : w131897 → Γ) : X
L140 theorem   w357961.w080701.w660725 :: private theorem w660725 (B : w036615) (y : X) : B.w662836 y ↔ ∀ g : w328301, w046331.w906595 B.v910903 B.w511153 g → g • y = y
L149 theorem   w357961.w080701.v050344.mono :: theorem v050344.mono {Z : w131897 → Γ} {Z' : w131897 → Δ} {y : X} (h : v050344 Z y) (w512847 : w704569 Z Z') : v050344 Z' y
L151 theorem   w357961.w080701.v050344.smul :: theorem v050344.smul {Z : w131897 → Γ} {y : X} (h : v050344 Z y) (g : w328301) : v050344 (w205776 g Z) (g • y)
L153 theorem   w357961.w080701.w610132.v062926 :: theorem w610132.v062926 {y : X} (h : w610132 y) (Z : w131897 → Γ) : v050344 Z y
L154 theorem   w357961.w080701.v050344.w982659 :: theorem v050344.w982659 {Z : w131897 → Γ} {y : X} (h : v050344 Z y) (w512847 : Loc Z) : w406324 y
L156 theorem   w357961.w080701.v050344.w658189 :: theorem v050344.w658189 {Z : w131897 → Γ} {y : X} (h : v050344 Z y) {I : Finset v642603} (w512847 : DependsOn Z (I : Set v642603)) : w964890 I y
L158 theorem   w357961.w080701.v050344.on :: theorem v050344.on {Z : w131897 → Γ} {y : X} (h : v050344 Z y) {B : w036615} (w512847 : B.w901580 Z) : B.w662836 y
L160 theorem   w357961.w080701.w964890.mono :: theorem w964890.mono {I J : Finset v642603} {y : X} (h : w964890 I y) (w513829 : I ⊆ J) : w964890 J y
L162 theorem   w357961.w080701.w964890.w800454 :: theorem w964890.w800454 {I I₁ I₂ : Finset v642603} {y : X} (h : w964890 (I ∪ I₁) y) {g : w328301} (hg : w617952 g I₁ I₂) (hd : Disjoint I (I₁ ∪ I₂)) : w964890 (I ∪ I₂) (g • y)
L167 theorem   w357961.w080701.w964890.renaming :: theorem w964890.renaming {I : Finset v642603} {y : X} (h : w964890 I y) {g : w328301} (hg : Renaming g.1 I) : w964890 I (g • y)
L170 theorem   w357961.w080701.w036615.w662836.w590214 :: theorem w036615.w662836.w590214 {B : w036615} {y : X} (h : B.w662836 y) : w748083 y
L174 theorem   w357961.w080701.v050344.w590214 :: theorem v050344.w590214 {Z : w131897 → Γ} {y : X} (h : v050344 Z y) (w512847 : Loc Z) : w748083 y
L175 theorem   w357961.w080701.w036615.w381547 :: theorem w036615.w381547 {B B' : w036615} (h : B.v910903 = B'.v910903) (h' : B.w511153 = B'.w511153) (y : X) : B.w662836 y ↔ B'.w662836 y
L177 theorem   w357961.w080701.Eqv.v062926 :: theorem Eqv.v062926 [Fintype Γ] {x : (w131897 → Γ) → X} (h : Eqv x) {E : w131897 → Γ} (hE : w369767 E) : v050344 E (x E)
L179 theorem   w357961.w080701.Eqv.comp :: theorem Eqv.comp [Fintype Γ] [Fintype Δ] {x : (w131897 → Δ) → X} (h : Eqv x) {f : Γ → Δ} (hf : v527728 f) : Eqv fun E : w131897 → Γ => x (f ∘ E)
L181 theorem   w357961.w080701.w470654 :: theorem w470654 {E₀ : w131897 → Γ} {y : X} (h : v050344 E₀ y) (g : w328301) : w963006 E₀ y (w205776 g E₀) = g • y
L185 theorem   w357961.w080701.w621449 :: theorem w621449 [Fintype Γ] {E₀ : w131897 → Γ} {y : X} (h₀ : w369767 E₀) (h : v050344 E₀ y) : Eqv (w963006 E₀ y) ∧ w963006 E₀ y E₀ = y
L192 def       w357961.w080701.w831599 :: def w831599 (Z : w131897 → Γ) (u : X) : X
L193 def       w357961.w080701.w962033 :: def w962033 (u : X) : X
L194 def       w357961.w080701.w497544 :: def w497544 (I : Finset v642603) (u : X) : X
L195 def       w357961.w080701.w521195 :: def w521195 (x : X) : Prop
L198 theorem   w357961.w080701.w834850 :: theorem w834850 (g : w328301) : g • (0 : X) = 0
L200 theorem   w357961.w080701.w497732 :: theorem w497732 (g : w328301) (x y : X) : g • (x ⊞₂ y) = g • x ⊞₂ g • y
L202 theorem   w357961.w080701.w446982 :: theorem w446982 (g : w328301) (x y : X) : w530770 (g • x) (g • y) = w530770 x y
L204 theorem   w357961.w080701.w093033 :: theorem w093033 (g : w328301) {σ : Type} (s : Finset σ) (u : σ → X) : g • w381257 s u = w381257 s fun i => g • u i
L209 theorem   w357961.w080701.w942978 :: theorem w942978 (g : w328301) {𝒦 : Set X} (h : w248633 𝒦) (u : X) : g • proj 𝒦 u = proj ((g • ·) '' 𝒦) (g • u)
L211 theorem   w357961.w080701.w822078 :: theorem w822078 (S : Set w328301) : w848504 {y : X | ∀ g ∈ S, g • y = y} ∧ IsClosed {y : X | ∀ g ∈ S, g • y = y}
L216 theorem   w357961.w080701.w140289 :: theorem w140289 (Z : w131897 → Γ) : w848504 {y : X | v050344 Z y} ∧ IsClosed {y : X | v050344 Z y}
L217 theorem   w357961.w080701.w070370 :: theorem w070370 : w848504 {y : X | w610132 y} ∧ IsClosed {y : X | w610132 y}
L219 theorem   w357961.w080701.w070183 :: theorem w070183 (I : Finset v642603) : w848504 {y : X | w964890 I y} ∧ IsClosed {y : X | w964890 I y}
L223 theorem   w357961.w080701.w607628 :: theorem w607628 (B : w036615) : w848504 {y : X | B.w662836 y} ∧ IsClosed {y : X | B.w662836 y}
L226 theorem   w357961.w080701.w890222 :: private theorem w890222 (Z : w131897 → Γ) : w248633 {y : X | v050344 Z y}
L227 theorem   w357961.w080701.w422344 :: private theorem w422344 (I : Finset v642603) : w248633 {y : X | w964890 I y}
L229 theorem   w357961.w080701.w960837 :: private theorem w960837 (g : w328301) (x : X) : w225675 (g • x) = w225675 x
L230 theorem   w357961.w080701.w745666 :: private theorem w745666 {g : w328301} {𝒦 : Set X} (h : w248633 𝒦) (hg : ∀ y ∈ 𝒦, g • y ∈ 𝒦) (hg' : ∀ y ∈ 𝒦, g⁻¹ • y ∈ 𝒦) (u : X) : g • proj 𝒦 u = proj 𝒦 (g • u)
L236 theorem   w357961.w080701.w143297 :: private theorem w143297 {g : w328301} {𝒦 : Set X} (h : w248633 𝒦) (hg : ∀ y ∈ 𝒦, g • y = y) (u : X) : proj 𝒦 (g • u) = proj 𝒦 u
L240 theorem   w357961.w080701.w622988 :: theorem w622988 (g : w328301) (Z : w131897 → Γ) (u : X) : g • w831599 Z u = w831599 (w205776 g Z) (g • u)
L245 theorem   w357961.w080701.w406459 :: theorem w406459 (g : w328301) (u : X) : w962033 (g • u) = w962033 u ∧ g • w962033 u = w962033 u
L248 theorem   w357961.w080701.w542026 :: theorem w542026 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : w704569 Z Z') (h' : w704569 Z' Z) (u : X) : w831599 Z u = w831599 Z' u
L250 theorem   w357961.w080701.w487753 :: theorem w487753 (c : Γ) (u : X) : w831599 (fun _ => c) u = w962033 u
L252 theorem   w357961.w080701.w999140 :: theorem w999140 (x : X) : w521195 x ↔ w962033 x = 0
L256 theorem   w357961.w080701.w521195.g :: theorem w521195.g {x : X} (h : w521195 x) (g : w328301) : w521195 (g • x)
L258 theorem   w357961.w080701.w521195.smul :: theorem w521195.smul {x : X} (h : w521195 x) (c : ℝ≥0) : w521195 (c • x)
L260 theorem   w357961.w080701.w622094 :: theorem w622094 : IsClosed {x : X | w521195 x}
L265 structure w357961.w080701.w986132 :: structure w986132 (I I₁ : Finset v642603) (σ : ℕ → w328301) (J : ℕ → Finset v642603) : Prop where w306285 : Disjoint I I₁ w800454 : ∀ i, w617952 (σ i) I₁ (J i) w215328 : ∀ i, Disjoint (J i) (I ∪ I₁) w821279 : Pairwise fun i i' => Disjoint (J i) (J i')
L270 theorem   w357961.w080701.w235487 :: theorem w235487 {I I₁ : Finset v642603} (h : Disjoint I I₁) (I₀ : Finset v642603) : ∃ σ J, w986132 I I₁ σ J ∧ ∀ i, Disjoint (J i) I₀
L276 theorem   w357961.w080701.w080078 :: private theorem w080078 {g : w328301} {I : Finset v642603} (hg : Renaming g.1 I) (u : X) : g • w497544 I u = w497544 I (g • u)
L280 theorem   w357961.w080701.w678890 :: private theorem w678890 {g : w328301} {I I' : Finset v642603} (hg : Renaming g.1 I') (hd : Disjoint I I') (u : X) : w497544 I (g • u) = w497544 I u
L282 theorem   w357961.w080701.w574158 :: private theorem w574158 {I I₁ I₂ : Finset v642603} {u : X} (hu : w964890 (I ∪ I₁) u) (h : Disjoint I₁ (I ∪ I₂)) : w497544 (I ∪ I₂) u = w497544 I u
L296 theorem   w357961.w080701.w986132.w560302 :: private theorem w986132.w560302 {I I₁ σ J} (h : w986132 I I₁ σ J) {u : X} (hu : w964890 (I ∪ I₁) u) : w046331.w355524 (fun i => σ i • u) (w497544 I u)
L307 theorem   w357961.w080701.w325450 :: private theorem w325450 {x : ℕ → X} {p : X} {r : ℝ} (h : w046331.w355524 x p) (hr : ∀ i, w225675 (x i) ≤ r) {N : ℕ} (hN : 0 < N) : dist (w114542 x N) p ^ 2 ≤ r ^ 2 / N
L312 theorem   w357961.w080701.w149863 :: theorem w149863 {I I₁ : Finset v642603} (hd : Disjoint I I₁) {Z : w131897 → Γ} {Z₁ : w131897 → Δ} (w512847 : DependsOn Z (I : Set v642603)) (w641926 : DependsOn Z₁ (I₁ : Set v642603)) {u : X} (hu : v050344 (v908891 Z Z₁) u) : w497544 I u = w831599 Z u
L330 theorem   w357961.w080701.w222082 :: theorem w222082 {I₁ : Finset v642603} {u : X} (hu : w964890 I₁ u) : w497544 ∅ u = w962033 u
L333 theorem   w357961.w080701.w067924 :: theorem w067924 {Z : w131897 → Γ} {Z' : w131897 → Δ} {E : w131897 → Θ} (h : w917932 Z Z' E) (hE : w704569 E Z) {u : X} (hu : v050344 Z' u) : w831599 Z u = w831599 E u
L343 theorem   w357961.w080701.w821894 :: theorem w821894 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') {u : X} (hu : v050344 Z' u) : w831599 Z u = w962033 u
L345 theorem   w357961.w080701.w699592 :: theorem w699592 {I I₀ : Finset v642603} (hd : Disjoint I I₀) {Z : w131897 → Γ} (w512847 : DependsOn Z (I : Set v642603)) {u : X} (hu : w964890 I u) : proj {y : X | ∀ (g : w328301) (I' : Finset v642603), w205776 g Z = Z → Renaming g.1 I' → Disjoint I' I₀ → g • 
L356 theorem   w357961.w080701.w390182 :: theorem w390182 {I : Finset v642603} {Z : w131897 → Γ} (w512847 : DependsOn Z (I : Set v642603)) (u : X) : w964890 I (w831599 Z u)
L358 theorem   w357961.w080701.w858491 :: theorem w858491 {I I₁ σ J} (h : w986132 I I₁ σ J) {u : X} (hu : w964890 (I ∪ I₁) u) {N : ℕ} (hN : 0 < N) : dist (w114542 (fun i => σ i • u) N) (w497544 I u) ^ 2 ≤ w225675 u ^ 2 / N
L361 structure w357961.w080701.w353212 :: structure w353212 (Z : w131897 → Γ) (w847231 : ℕ → w131897 → Δ) (g : ℕ → w328301) : Prop where keep : ∀ i, w205776 (g i) Z = Z move : ∀ i, w205776 (g i) (w847231 0) = w847231 i ind : ∀ i, Indep (w847231 i) (v908891 Z fun ω (l : Fin i) => w847231 l ω)
L365 theorem   w357961.w080701.w616886 :: theorem w616886 {Z : w131897 → Γ} {w847231 : ℕ → w131897 → Δ} {g} (h : w353212 Z w847231 g) {u : X} (hu : v050344 (v908891 Z (w847231 0)) u) : (∀ N : ℕ, 0 < N → dist (w114542 (fun i => g i • u) N) (w831599 Z u) ^ 2 ≤ w225675 u ^ 2 / N) ∧ Tendsto (w199037 fun i
L378 theorem   w357961.w080701.w857492 :: theorem w857492 (S : Subgroup w328301) [Fintype S] (u : X) {N : ℕ} (hN : 0 < N) : (∑ g : Fin N → S, dist (w114542 (fun i => if h : i < N then (g ⟨i, h⟩).1 • u else u) N) (proj {y : X | ∀ s ∈ S, s • y = y} u) ^ 2) / (Fintype.card S : ℝ) ^ N ≤ w225675 u ^ 2 / N
L392 theorem   w357961.w080701.w171519 :: theorem w171519 {Z : w131897 → Γ} (w512847 : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε) (I₀ : Finset v642603) : ∃ I ⊇ I₀, ∀ I' ⊇ I, dist (proj {y : X | ∀ g : w328301, w205776 g Z = Z → Renaming g.1 I' → g • y = y} u) (w831599 Z u) ≤ ε


---

## Assistant

_Thinking:_

Analyzing the conditional-expectation projection engine and related cone metric definitions and lemmas.

_Thinking:_

Renaming private declarations and aligning boxSum and mean lemmas with closed-cone projections.

_Thinking:_

Extending closed-cone and equivariance lemmas for conditional expectation and projection operators.

M28661 is the cone-metric conditional-expectation engine. Writing Batch 3 (M27881 inner cone + M28661).

**Tool: edit**

**Input:**
```json
{
  "path": "tools/core_names.py",
  "oldString": "    # CORE_BATCH_NEXT\n}",
  "newString": "    # --- P.M27881 inner-product cone ---\n    \"w357961.w075803.w593988\": (\"InnerProductCone\", \"medium\"),\n    \"w357961.w075803.w757738\": (\"inner_comm\", \"medium\"),\n    \"w357961.w075803.w222326\": (\"dist_sq\", \"medium\"),\n    \"w357961.w075803.w090086\": (\"inner_smul_left\", \"medium\"),\n    \"w357961.w075803.w675547\": (\"box_comm\", \"medium\"),\n    \"w357961.w075803.w145691\": (\"box_zero\", \"medium\"),\n    \"w357961.w075803.w390349\": (\"smul_box\", \"medium\"),\n    \"w357961.w075803.w949865\": (\"box_add_smul\", \"low\"),\n    \"w357961.w075803.w739568\": (\"inner_box_self\", \"medium\"),\n    \"w357961.w075803.w966168\": (\"dist_box_le\", \"medium\"),\n    \"w357961.w075803.w593988.v052705\": (\"ofBoxClosed\", \"low\"),\n    \"w357961.w075803.w593988.w386092\": (\"inner_zero_left\", \"high\"),\n    \"w357961.w075803.w593988.w935995\": (\"inner_zero_right\", \"high\"),\n    \"w357961.w075803.w593988.w803044\": (\"norm_sq\", \"medium\"),\n    \"w357961.w075803.w593988.w575622\": (\"smul_zero\", \"high\"),\n    \"w357961.w075803.w593988.w760490\": (\"inner_smul_right\", \"high\"),\n    \"w357961.w075803.w593988.w360990\": (\"inner_polarization\", \"medium\"),\n    \"w357961.w075803.w593988.w248048\": (\"inner_le_norm\", \"medium\"),\n    \"w357961.w075803.w593988.v039638\": (\"dist_smul\", \"medium\"),\n    \"w357961.w075803.w593988.w889675\": (\"norm_smul\", \"medium\"),\n    \"w357961.w075803.w593988.w800711\": (\"dist_smul_smul\", \"medium\"),\n    \"w357961.w075803.w593988.w735373\": (\"inner_sub_le\", \"medium\"),\n    \"w357961.w075803.w593988.w266899\": (\"dist_box_le\", \"medium\"),\n    \"w357961.w075803.w593988.w919409\": (\"dist_box_self_le\", \"low\"),\n    \"w357961.w075803.w593988.v990159\": (\"midpoint_le\", \"medium\"),\n    \"w357961.w075803.w593988.w491093\": (\"continuous_inner\", \"medium\"),\n    \"w357961.w075803.w593988.w327532\": (\"continuous_box\", \"medium\"),\n    \"w357961.w075803.w593988.w629375\": (\"continuous_smul\", \"medium\"),\n    \"w357961.w075803.w420173\": (\"LinearComb\", \"medium\"),\n    \"w357961.w075803.w420173.w551830\": (\"comb_zero\", \"medium\"),\n    \"w357961.w075803.w420173.w350101\": (\"dist_comb_sq\", \"medium\"),\n    \"w357961.w075803.w420173.w395322\": (\"continuous_comb\", \"medium\"),\n    \"w357961.w075803.w420173.w207127\": (\"inner_comb_sum\", \"medium\"),\n    \"w357961.w075803.w420173.w079297\": (\"exists_comb_restrict\", \"medium\"),\n    # --- P.M28661 conditional expectation in cone metrics ---\n    \"w357961.w080701.w848504\": (\"ConeSet\", \"low\"),\n    \"w357961.w080701.w502595\": (\"boxSum\", \"high\"),\n    \"w357961.w080701.w114542\": (\"mean\", \"low\"),\n    \"w357961.w080701.w381257\": (\"finsetBoxSum\", \"low\"),\n    \"w357961.w080701.w199037\": (\"normMean\", \"low\"),\n    \"w357961.w080701.w499190\": (\"interp\", \"low\"),\n    \"w357961.w080701.w983534\": (\"boxSum_eq\", \"low\"),\n    \"w357961.w080701.w449330\": (\"mean_succ\", \"low\"),\n    \"w357961.w080701.w848504.w014900\": (\"isProjClosed\", \"low\"),\n    \"w357961.w080701.w848504.v911682\": (\"closure_mem\", \"low\"),\n    \"w357961.w080701.w142346\": (\"halfspace_closed\", \"low\"),\n    \"w357961.w080701.w304560\": (\"proj_spec\", \"medium\"),\n    \"w357961.w080701.w394038\": (\"proj_eq_of_inner_eq\", \"low\"),\n    \"w357961.w080701.w270718\": (\"mean_variance\", \"medium\"),\n    \"w357961.w080701.w172238\": (\"sum_inner_le\", \"low\"),\n    \"w357961.w080701.w667358\": (\"finset_sum_inner_le\", \"low\"),\n    \"w357961.w080701.w178317\": (\"mean_dist_le\", \"low\"),\n    \"w357961.w080701.w848504.w381257\": (\"finsetBoxSum_mem\", \"low\"),\n    \"w357961.w080701.w121177\": (\"finsetBoxSum_dist_le\", \"low\"),\n    \"w357961.w080701.w665105\": (\"finsetBoxSum_insert\", \"low\"),\n    \"w357961.w080701.v224196\": (\"proj_proj_le\", \"low\"),\n    \"w357961.w080701.v050344\": (\"measurableWrt\", \"medium\"),\n    \"w357961.w080701.w610132\": (\"forallMeasurable\", \"low\"),\n    \"w357961.w080701.w964890\": (\"dependsOnlyOn\", \"medium\"),\n    \"w357961.w080701.w036615.w662836\": (\"measurableB\", \"low\"),\n    \"w357961.w080701.w748083\": (\"factored\", \"low\"),\n    \"w357961.w080701.w406324\": (\"locFactored\", \"low\"),\n    \"w357961.w080701.w963006\": (\"transport\", \"low\"),\n    \"w357961.w080701.w660725\": (\"measurableB_iff_fixed\", \"low\"),\n    \"w357961.w080701.w610132.v062926\": (\"measurable_of\", \"low\"),\n    \"w357961.w080701.v050344.w982659\": (\"toLocFactored\", \"low\"),\n    \"w357961.w080701.v050344.w658189\": (\"toDependsOnly\", \"low\"),\n    \"w357961.w080701.v050344.w590214\": (\"toFactored\", \"low\"),\n    \"w357961.w080701.w964890.w800454\": (\"renameSupport\", \"low\"),\n    \"w357961.w080701.w036615.w662836.w590214\": (\"toFactored\", \"low\"),\n    \"w357961.w080701.w036615.w381547\": (\"eq_of_eq_params\", \"low\"),\n    \"w357961.w080701.Eqv.v062926\": (\"measurable_of\", \"low\"),\n    \"w357961.w080701.w470654\": (\"transport_smul\", \"low\"),\n    \"w357961.w080701.w621449\": (\"existsTransport\", \"low\"),\n    \"w357961.w080701.w831599\": (\"condExp\", \"medium\"),\n    \"w357961.w080701.w962033\": (\"meanProj\", \"medium\"),\n    \"w357961.w080701.w497544\": (\"condExpOn\", \"medium\"),\n    \"w357961.w080701.w521195\": (\"meanZero\", \"medium\"),\n    \"w357961.w080701.w834850\": (\"smul_zero\", \"medium\"),\n    \"w357961.w080701.w497732\": (\"smul_box\", \"medium\"),\n    \"w357961.w080701.w446982\": (\"inner_smul\", \"medium\"),\n    \"w357961.w080701.w093033\": (\"smul_finsetBoxSum\", \"low\"),\n    \"w357961.w080701.w942978\": (\"proj_smul\", \"low\"),\n    \"w357961.w080701.w822078\": (\"fixedSet_closed\", \"low\"),\n    \"w357961.w080701.w140289\": (\"measurableSet_closed\", \"low\"),\n    \"w357961.w080701.w070370\": (\"forallMeasurable_closed\", \"low\"),\n    \"w357961.w080701.w070183\": (\"dependsOnlyOn_closed\", \"low\"),\n    \"w357961.w080701.w607628\": (\"measurableB_closed\", \"low\"),\n    \"w357961.w080701.w890222\": (\"measurable_proj\", \"low\"),\n    \"w357961.w080701.w422344\": (\"dependsOnlyOn_proj\", \"low\"),\n    \"w357961.w080701.w960837\": (\"norm_smul\", \"low\"),\n    \"w357961.w080701.w745666\": (\"proj_smul_of_invariant\", \"low\"),\n    \"w357961.w080701.w143297\": (\"proj_fixed\", \"low\"),\n    \"w357961.w080701.w622988\": (\"condExp_smul\", \"medium\"),\n    \"w357961.w080701.w406459\": (\"meanProj_fixed\", \"medium\"),\n    \"w357961.w080701.w542026\": (\"condExp_eq_of_equiv\", \"low\"),\n    \"w357961.w080701.w487753\": (\"condExp_const\", \"medium\"),\n    \"w357961.w080701.w999140\": (\"meanZero_iff\", \"medium\"),\n    \"w357961.w080701.w622094\": (\"meanZero_closed\", \"medium\"),\n    \"w357961.w080701.w986132\": (\"RenamingSeq\", \"low\"),\n    \"w357961.w080701.w235487\": (\"exists_renamingSeq\", \"low\"),\n    \"w357961.w080701.w080078\": (\"condExpOn_renaming\", \"low\"),\n    \"w357961.w080701.w678890\": (\"condExpOn_renaming_disjoint\", \"low\"),\n    \"w357961.w080701.w574158\": (\"condExpOn_move\", \"low\"),\n    \"w357961.w080701.w986132.w560302\": (\"avg_tendsto\", \"low\"),\n    \"w357961.w080701.w325450\": (\"avg_rate\", \"low\"),\n    \"w357961.w080701.w149863\": (\"condExpOn_eq_condExp\", \"medium\"),\n    \"w357961.w080701.w222082\": (\"condExpOn_empty\", \"medium\"),\n    \"w357961.w080701.w067924\": (\"condExp_eq_of_det\", \"low\"),\n    \"w357961.w080701.w821894\": (\"condExp_of_indep\", \"medium\"),\n    \"w357961.w080701.w699592\": (\"proj_eq_condExpOn\", \"low\"),\n    \"w357961.w080701.w390182\": (\"condExpOn_mem\", \"medium\"),\n    \"w357961.w080701.w858491\": (\"renaming_avg_rate\", \"low\"),\n    \"w357961.w080701.w353212\": (\"IndependentCopies\", \"medium\"),\n    \"w357961.w080701.w616886\": (\"copies_avg\", \"medium\"),\n    \"w357961.w080701.w857492\": (\"subgroup_avg_bound\", \"low\"),\n    \"w357961.w080701.w171519\": (\"loc_approx\", \"low\"),\n    # CORE_BATCH_NEXT\n}"
}
```

Edited tools/core_names.py (1 replacement)

**Tool: edit**

**Input:**
```json
{
  "path": "tools/core_names.py",
  "oldString": "    # NS_BATCH_NEXT\n}",
  "newString": "    \"w357961.w075803\": (\"Core.InnerCone\", \"medium\"),\n    \"w357961.w075803.w593988\": (\"Core.InnerCone.InnerProductCone\", \"medium\"),\n    \"w357961.w075803.w420173\": (\"Core.InnerCone.LinearComb\", \"medium\"),\n    # NS_BATCH_NEXT\n}"
}
```

Edited tools/core_names.py (1 replacement)

**Tool: edit**

**Input:**
```json
{
  "path": "tools/core_names.py",
  "oldString": "    # MOD_BATCH_NEXT\n}",
  "newString": "    \"P.M27881\": (\"Core.InnerCone.Defs\", \"inner-product cone class w593988, its API, subtype inheritance, Gram-matrix linear combinations\", \"high\"),\n    \"P.M28661\": (\"Core.Random.CondExp\", \"conditional expectation in cone metrics: measurable/factored points, metric projections, mean convergence over independent copies and renamings\", \"medium\"),\n    # MOD_BATCH_NEXT\n}"
}
```

Edited tools/core_names.py (1 replacement)

---

## Assistant

_Thinking:_



**Tool: shell**

**Input:**
```json
{
  "command": "python3 - << 'PY'\nimport sqlite3\ncon=sqlite3.connect('index/repo.sqlite'); con.row_factory=sqlite3.Row\nfor m in ['P.M62551','P.M68071','P.M01722']:\n    mm=con.execute(\"SELECT canonical_sha FROM modules WHERE module=?\",(m,)).fetchone()[0]\n    print(f\"\\n===== {m} =====\")\n    for r in con.execute(\"SELECT full_name,kind,line_no,signature FROM declarations WHERE defined_in_module=? AND defined_in_sha256=? ORDER BY line_no\", (m, mm)):\n        print(f\"L{r['line_no']} {r['kind']:8} {r['full_name']} :: {r['signature'][:230]}\")\nPY"
}
```


===== P.M62551 =====
L16 theorem  w357961.w080701.w521195.v463997 :: theorem w521195.v463997 {x : W.M.F} (h : w521195 x) : x.v463997 = 0
L17 theorem  w357961.w080701.w090610 :: theorem w090610 {x : w142571 v642603} (h : x.v818032) : w521195 (W.F x)
L18 theorem  w357961.w080701.w386961 :: theorem w386961 {Z : w131897 → Γ} (h : Loc Z) : w521195 (w851296 W Z)
L19 theorem  w357961.w080701.w036615.w252960 :: theorem w036615.w252960 (B : w036615) : w521195 (B.top W) ∧ w521195 (B.v480196 W)
L24 theorem  w357961.w080701.w038301 :: theorem w038301 {x x' : W.M.F} (h : w521195 x) (h' : w521195 x') (h'' : w521195 (x ⊞₂ x')) (h0 : ∀ p : W.M.F, w610132 p → w530770 x p = 0 ∧ w530770 x' p = 0) (a b : ℝ≥0) : w521195 (a • x ⊞₂ b • x')
L30 theorem  w357961.w080701.w047611 :: private theorem w047611 {a a' x : W.M.F} (h : w560912.w880964 a a') (hx : w560912.w746031 a a' x) : w478944 a a' x
L32 theorem  w357961.w080701.w373864 :: private theorem w373864 {a a' x p : W.M.F} (h : w560912.w880964 a a') (hx : w478944 a a' x) (hp : w478944 a a' p) (c : ℝ≥0) : w530770 (x ⊞₂ c • a) p = w530770 x p + c * w530770 a p
L35 theorem  w357961.w080701.w623087.w252960 :: theorem w623087.w252960 {Ξ w264715 x y : W.M.F} (w943557 : w560912.w880964 Ξ w264715) (hy : w560912.w746031 Ξ w264715 y) (h : w623087 Ξ x y) (hN : w521195 y) (hk : ∀ p : W.M.F, w610132 p → w560912.w746031 Ξ w264715 p ∧ w530770 Ξ p
L50 theorem  w357961.w080701.v777704 :: theorem v777704 {I : Finset v642603} {U : W.M.Sub Unit} (hU : U ∈ w127576 w142571.v818032 W.F I) {ι : Type} [Fintype ι] {S : W.M.Sub ι} (hS : w788341 W I S) : w322504.w553964 (M
L53 theorem  w357961.w080701.w887121 :: theorem w887121 {B : w036615} {x y : W.M.F} (hN : w521195 x) (hx : B.w662836 x) (hy : B.w932892 W y) : w530770 x y = 0
L55 theorem  w357961.w080701.w450247 :: theorem w450247 {I I' : Finset v642603} (hd : Disjoint I I') {x y : W.M.F} (hN : w521195 x) (hx : w964890 I x) (hy : w964890 I' y) : w530770 x y = 0
L57 theorem  w357961.w080701.w145035 :: theorem w145035 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : w521195 x) (hx : v050344 Z x) (hy : v050344 Z' y) : w530770 x y = 0
L62 theorem  w357961.w080701.w610132.w658189 :: private theorem w610132.w658189 {p : W.M.F} (hp : w610132 p) : w964890 ∅ p
L63 theorem  w357961.w080701.w610132.v187697 :: private theorem w610132.v187697 {p : W.M.F} (hp : w610132 p) (B : w036615) : B.w932892 W p
L66 theorem  w357961.w080701.w521195.w520991 :: theorem w521195.w520991 {x p : W.M.F} (hN : w521195 x) (hx : w748083 x) (hp : w610132 p) : w530770 x p = 0
L70 theorem  w357961.w080701.w438976 :: private theorem w438976 (x : W.M.F) : w848504 (Set.range fun c : ℝ≥0 => c • x) where zero
L74 theorem  w357961.w080701.w375557 :: private theorem w375557 {B : w036615} {x y y' : W.M.F} (hN : w521195 x) (hx : B.w662836 x) (hy : B.w932892 W y) (hy' : B.w932892 W y') (a b : ℝ≥0) : dist (a • x ⊞₂ y) (b • x ⊞₂ y') ^ 2 = dist (a • x) (b • x) ^ 2 + dist y y' ^ 2 ∧ 
L80 theorem  w357961.w080701.w725068 :: private theorem w725068 {B : w036615} {x y u : W.M.F} (hN : w521195 x) (hx : B.w662836 x) (hy : B.w932892 W y) (hu : B.w932892 W u) : w530770 (x ⊞₂ y) u = w530770 y u
L82 theorem  w357961.w080701.w890365 :: theorem w890365 {B : w036615} {x y y' : W.M.F} (hN : w521195 x) (hx : B.w662836 x) (hy : B.w932892 W y) (hy' : B.w932892 W y') : dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y'
L86 theorem  w357961.w080701.w408906 :: theorem w408906 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') {x y y' : W.M.F} (hN : w521195 x) (hx : v050344 Z x) (hy : v050344 Z' y) (hy' : v050344 Z' y') : dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y)
L91 theorem  w357961.w080701.w328863 :: theorem w328863 {B : w036615} {x y : W.M.F} (hN : w521195 x) (hx : B.w662836 x) (hy : B.w932892 W y) (hN' : w521195 y) : w521195 (x ⊞₂ y)
L93 theorem  w357961.w080701.w025576 :: theorem w025576 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : w521195 x) (hx : v050344 Z x) (hy : v050344 Z' y) : w962033 (x ⊞₂ y) = w962033 y ∧ (w521195 y → w521195 (x ⊞₂ y))
L98 theorem  w357961.w080701.w280000 :: theorem w280000 {B : w036615} {𝒦 : Set W.M.F} (w209780 : w848504 𝒦) (hN : ∀ x ∈ 𝒦, w521195 x ∧ B.w662836 x) {x x' y y' : W.M.F} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : B.w932892 W y) (hy' : B.w932892 W y') : dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2
L103 theorem  w357961.w080701.w986775 :: theorem w986775 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') {x x' y y' : W.M.F} (hN : w521195 x) (hN' : w521195 x') (w862039 : w521195 (x ⊞₂ x')) (hx : v050344 Z x) (hx' : v050344 Z x') (hy : v050344 Z' y) (hy' : v050344
L116 theorem  w357961.w080701.w749154 :: private theorem w749154 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, w131897 → Γ α} (h : w380137 Z) : ∃ B : σ → w036615, ∀ α, (∀ x : W.M.F, v050344 (Z α) x → (B α).w662836 x) ∧ ∀ β ≠ α, ∀ x : W.M.F, v050344 (Z β) x → ∃ J, Disjo
L124 def      w357961.w080701.w473946 :: private def w473946 {σ : Type} (l : List σ) (u : σ → W.M.F) : W.M.F
L127 theorem  w357961.w080701.w331611 :: private theorem w331611 {σ : Type} (l : List σ) (u : σ → W.M.F) (c : ℝ≥0) : c • w473946 l u = w473946 l fun α => c • u α
L134 theorem  w357961.w080701.w231101 :: private theorem w231101 {σ : Type} {𝒦 : Set W.M.F} (h : w848504 𝒦) {l : List σ} {u : σ → W.M.F} (hu : ∀ α ∈ l, u α ∈ 𝒦) : w473946 l u ∈ 𝒦
L141 theorem  w357961.w080701.w148982 :: private theorem w148982 {σ : Type} {l : List σ} (hl : l.Nodup) {u : σ → W.M.F} {a : σ} (hu : ∀ β ≠ a, u β = 0) : (a ∈ l → w473946 l u = u a) ∧ (a ∉ l → w473946 l u = 0)
L152 theorem  w357961.w080701.w229524 :: private theorem w229524 {σ : Type} {B : σ → w036615} {𝒦 : σ → Set W.M.F} (w209780 : ∀ α, w848504 (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, w521195 x ∧ (B α).w662836 x) (off : ∀ α β, β ≠ α → ∀ x ∈ 𝒦 β, (B α).w932892 W x) {x x' : σ → W.M.F} (hx 
L171 theorem  w357961.w080701.v306323 :: private theorem v306323 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, w131897 → Γ α} (h : w380137 Z) {𝒦 : σ → Set W.M.F} (w209780 : ∀ α, w848504 (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, w521195 x ∧ v050344 (Z α) x) {x x' : σ → W.M.F} (hx : 
L183 theorem  w357961.w080701.w437023 :: private theorem w437023 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, w131897 → Γ α} (h : w380137 Z) {𝒦 : σ → Set W.M.F} (w209780 : ∀ α, w848504 (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, w521195 x ∧ v050344 (Z α) x) : w848504 {y | ∃ x : σ → 
L194 theorem  w357961.w080701.w890687 :: theorem w890687 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, w131897 → Γ α} {Z' : w131897 → Δ} (h : w380137 Z) (h' : Indep (fun ω α => Z α ω) Z') {𝒦 : σ → Set W.M.F} (w209780 : ∀ α, w848504 (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, w521195 
L210 theorem  w357961.w080701.w525773 :: theorem w525773 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, w131897 → Γ α} (h : w380137 Z) {x : σ → W.M.F} (hx : ∀ α, w521195 (x α) ∧ v050344 (Z α) (x α)) : ∃ 𝒦 : Set W.M.F, w062227 𝒦 ∧ (∀ α, x α ∈ 𝒦) ∧ ∀ y ∈ 𝒦, w521195 y
L234 theorem  w357961.w080701.w838467 :: theorem w838467 {B : w036615} {a a' y : W.M.F} (h : w560912.w880964 a a') (ha : w521195 a ∧ B.w662836 a) (ha' : w521195 a' ∧ B.w662836 a') (hy : B.w932892 W y) : w560912.w746031 a a' y ∧ w530770 a y = 0 ∧ w530770 a' y = 0
L239 theorem  w357961.w080701.w112637 :: theorem w112637 {a a' p : W.M.F} (h : w560912.w880964 a a') (ha : w521195 a ∧ w748083 a) (ha' : w521195 a' ∧ w748083 a') (hp : w610132 p) : w560912.w746031 a a' p ∧ w530770 a p = 0 ∧ w530770 a' p = 0
L244 theorem  w357961.w080701.w524001 :: theorem w524001 {a a' x : W.M.F} (h : w560912.w880964 a a') (ha : w521195 a ∧ w748083 a) (ha' : w521195 a' ∧ w748083 a') (hx : w521195 x) (hk : w560912.w746031 a a' x) (c : ℝ≥0) : w521195 (x ⊞₂ c • a) ∧ w521195 (x ⊞₂ c • a')
L252 theorem  w357961.w080701.v387518 :: theorem v387518 {B : w036615} {x w972207 : W.M.F} (hx : w521195 x ∧ B.w662836 x) (hxc : w521195 w972207 ∧ B.w662836 w972207) (h : x ⊞₂ w972207 = B.top W) : w560912.w880964 x (w972207 ⊞₂ B.v480196 W) ∧ w521195 (w972207 ⊞₂ B.v480196
L270 theorem  w357961.w080701.w755866 :: theorem w755866 (h : w313321 w142571.v818032 W.F) {x : W.M.F} (hx : x.v463997 = 0) : w521195 x

===== P.M68071 =====
L16 theorem  w357961.w080701.Loc.w086469 :: theorem Loc.w086469 {Z : w131897 → Γ} (h : Loc Z) : ∃ I, v973332.w662836 (Setoid.ker Z) I
L18 theorem  w357961.w080701.w032979 :: theorem w032979 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : w704569 Z' Z) : Setoid.ker Z ≤ Setoid.ker Z'
L20 theorem  w357961.w080701.w981021 :: theorem w981021 (Z : w131897 → Γ) (Z' : w131897 → Δ) : Setoid.ker (v908891 Z Z') = Setoid.ker Z ⊓ Setoid.ker Z'
L22 theorem  w357961.w080701.w765736 :: theorem w765736 {Z : w131897 → Γ} {I : Finset v642603} (h : v973332.w662836 (Setoid.ker Z) I) : w536605 I (Setoid.ker Z) = H Z
L24 theorem  w357961.w080701.w515599 :: theorem w515599 (g : w328301) {x : w142571 v642603} (h : x.v818032) : g • W.F x = W.F (x.move g.1)
L26 theorem  w357961.w080701.w437213 :: theorem w437213 {Z : w131897 → Γ} (h : Loc Z) : (w142571.F (Setoid.ker Z)).v818032
L27 theorem  w357961.w080701.w700113 :: theorem w700113 (g : w328301) {Z : w131897 → Γ} (h : Loc Z) : g • w851296 W Z = w851296 W (w205776 g Z)
L29 theorem  w357961.w080701.w715882 :: theorem w715882 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : w704569 Z Z') (h' : w704569 Z' Z) : w851296 W Z = w851296 W Z'
L31 theorem  w357961.w080701.w866599 :: theorem w866599 {Z : w131897 → Γ} (h : Loc Z) : v050344 Z (w851296 W Z)
L32 theorem  w357961.w080701.w401404 :: theorem w401404 [Fintype Γ] : Eqv (w851296 W : (w131897 → Γ) → W.M.F)
L33 theorem  w357961.w080701.w246748 :: theorem w246748 (c : Γ) : w851296 W (fun _ => c) = 0
L36 theorem  w357961.w080701.w672735 :: private theorem w672735 {Z : w131897 → Γ} (h : Loc Z) : (w142571.F (Setoid.ker Z)).norm ^ 2 = H Z
L39 theorem  w357961.w080701.w720462 :: theorem w720462 {Z : w131897 → Γ} (h : Loc Z) : (w851296 W Z).v008408 = ProbabilityTheory.gaussianReal 0 (H Z).toNNReal
L46 theorem  w357961.w080701.w761826 :: theorem w761826 {Z : w131897 → Γ} (h : Loc Z) : w225675 (w851296 W Z) ^ 2 = H Z
L48 theorem  w357961.w080701.w040912 :: theorem w040912 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Loc Z) (h' : w704569 Z' Z) : w530770 (w851296 W Z) (w851296 W Z') = H Z'
L53 theorem  w357961.w080701.w705701 :: theorem w705701 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Loc Z) (h' : w704569 Z' Z) : dist (w851296 W Z) (w851296 W Z') ^ 2 = H Z - H Z'
L57 theorem  w357961.w080701.w626059 :: theorem w626059 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Loc Z) (h' : Loc Z') : dist (w851296 W Z) (w851296 W Z') ≤ √(H (v908891 Z Z') - H Z') + √(H (v908891 Z Z') - H Z)
L64 theorem  w357961.w080701.w878789 :: theorem w878789 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') : w851296 W (v908891 Z Z') = w851296 W Z ⊞₂ w851296 W Z' ∧ w530770 (w851296 W Z) (w851296 W Z') = 0
L81 theorem  w357961.w080701.w099116 :: theorem w099116 (g : w328301) (y : W.M.F) : (g • y).v008408 = y.v008408 ∧ (g • y).v463997 = y.v463997
L83 theorem  w357961.w080701.w278211 :: theorem w278211 (g : w328301) {n n' y : W.M.F} (h : w560912.w746031 n n' y) : w560912.w746031 (g • n) (g • n') (g • y)
L88 theorem  w357961.w080701.w166382 :: theorem w166382 (g : w328301) {n n' : W.M.F} (h : w560912.w880964 n n') : w560912.w880964 (g • n) (g • n')

===== P.M01722 =====
L14 theorem  w357961.w080701.v724198.w814336 :: theorem w814336 (A : w131897 → Prop) : 0 ≤ v780494 A
L15 theorem  w357961.w080701.v724198.w019106 :: theorem w019106 (A : w131897 → Prop) : v780494 A ≤ 1
L16 theorem  w357961.w080701.v724198.w344807 :: theorem w344807 {A B : w131897 → Prop} (h : ∀ ω, A ω → B ω) : v780494 A ≤ v780494 B
L17 theorem  w357961.w080701.v724198.w262259 :: theorem w262259 {A B : w131897 → Prop} (h : ∀ ω, A ω ↔ B ω) : v780494 A = v780494 B
L18 theorem  w357961.w080701.v724198.w206529 :: theorem w206529 {A : w131897 → Prop} (h : ∀ ω, ¬A ω) : v780494 A = 0
L20 theorem  w357961.w080701.v724198.w663582 :: theorem w663582 : v780494 (fun _ => True) = 1
L21 theorem  w357961.w080701.v724198.w325027 :: theorem w325027 {A B : w131897 → Prop} {τ : ℝ} (hB : v780494 (fun ω => ¬B ω) ≤ τ) (h : ∀ ω, B ω → A ω) : v780494 (fun ω => ¬A ω) ≤ τ
L23 theorem  w357961.w080701.v724198.w268309 :: theorem w268309 {A B C : w131897 → Prop} (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) : v780494 A ≤ v780494 B + v780494 C
L26 theorem  w357961.w080701.v724198.w227341 :: theorem w227341 (Z Z' : w131897 → Γ) (P : Γ → Prop) : v780494 (fun ω => P (Z ω)) ≤ v780494 (fun ω => P (Z' ω)) + v780494 fun ω => Z ω ≠ Z' ω
L29 theorem  w357961.w080701.v724198.w672579 :: theorem w672579 (Z Z' : w131897 → Γ) (P : Γ → Prop) :
L35 theorem  w357961.w080701.v724198.w863886 :: theorem w863886 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Loc Z) (h' : Loc Z') (f : Γ → Δ → Θ) : Loc fun ω => f (Z ω) (Z' ω)
L37 theorem  w357961.w080701.v724198.w307206 :: theorem w307206 (c : Γ) : Loc fun _ : w131897 => c
L38 theorem  w357961.w080701.v724198.w794093 :: theorem w794093 {A : w131897 → Prop} (h : Loc A) : MeasurableSet {ω | A ω}
L42 theorem  w357961.w080701.v724198.w378899 :: theorem w378899 (A : w131897 → Prop) {B : w131897 → Prop} (hB : Loc B) : v780494 A = v780494 (fun ω => A ω ∧ B ω) + v780494 fun ω => A ω ∧ ¬B ω
L45 theorem  w357961.w080701.v724198.w658072 :: theorem w658072 {A : w131897 → Prop} {W : w131897 → Γ} (hA : Loc A) (hW : Loc W) {s : Finset Γ} (hs : ∀ ω, W ω ∈ s) : v780494 A = ∑ w ∈ s, v780494 fun ω => A ω ∧ W ω = w
L54 theorem  w357961.w080701.v724198.w181075 :: theorem w181075 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Loc Z) (h' : Loc Z') : ∃ I : Finset v642603, DependsOn Z (I : Set v642603) ∧ DependsOn Z' (I : Set v642603)
L59 theorem  w357961.w080701.v724198.w873154 :: theorem w873154 {Z : w131897 → Γ} (h : Loc Z) : Indep Z fun _ => ()
L61 theorem  w357961.w080701.v724198.w838602 :: theorem w838602 {Z : w131897 → Γ} {Z' : w131897 → Δ} {Y : w131897 → Θ} (h : Indep Z Z') (hY : w704569 Y Z) : Indep Y Z'
L63 theorem  w357961.w080701.v724198.w667195 :: theorem w667195 {Z : w131897 → Γ} {Z' : w131897 → Δ} {Y : w131897 → Θ} (h : Indep Z Z') (hY : w704569 Y Z') : Indep Z Y
L65 theorem  w357961.w080701.v724198.w831634 :: theorem w831634 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') (P : Γ → Prop) (z : Δ) : v780494 (fun ω => P (Z ω) ∧ Z' ω = z) = v780494 (fun ω => P (Z ω)) * v780494 fun ω => Z' ω = z
L68 theorem  w357961.w080701.v724198.w841384 :: theorem w841384 [Fintype Γ] {E : w131897 → Γ} {Z : w131897 → Δ} (hE : w369767 E) (h : Indep E Z) (P : Δ → Γ → Prop) : v780494 (fun ω => P (Z ω) (E ω)) = 𝔼 c, v780494 fun ω => P (Z ω) c
L76 theorem  w357961.w080701.v724198.w445639 :: theorem w445639 [Fintype Γ] {E : w131897 → Γ} (hE : w369767 E) (P : Γ → Prop) : v780494 (fun ω => P (E ω)) = 𝔼 c, if P c then (1 : ℝ) else 0
L82 theorem  w357961.w080701.v724198.w950119 :: theorem w950119 [Fintype Γ] {E : w131897 → Γ} {Z : w131897 → Δ} (hE : w369767 E) (h : Indep E Z) (P : Δ → Γ → Prop) {m : ℝ} (hm : ∀ ω, ((Finset.univ.filter (P (Z ω))).card : ℝ) ≤ m) : v780494 (fun ω => P (Z ω) (E ω)) ≤ m / Fintype
L99 theorem  w357961.w080701.v724198.w841115 :: theorem w841115 {Z : w131897 → Δ} {V V' : w131897 → Γ} (w512847 : Loc Z) (hV : Loc V) (hV' : Loc V') {τ : ℝ} (h : ∀ A : Set (Δ × Γ), v780494 (fun ω => (Z ω, V ω) ∈ A) - v780494 (fun ω => (Z ω, V' ω) ∈ A) ≤ τ) : ∃ k : w328301, w205
L135 theorem  w357961.w080701.v724198.w642039 :: theorem w642039 [Fintype Γ] [Nonempty Γ] {Z : w131897 → Δ} {V : w131897 → Γ} (w512847 : Loc Z) (hV : Loc V) {τ : ℝ} (h : ∀ A : Set (Δ × Γ), v780494 (fun ω => (Z ω, V ω) ∈ A) ≤ (𝔼 c : Γ, v780494 fun ω => (Z ω, c) ∈ A) + τ) : ∃ E : 
L144 theorem  w357961.w080701.v724198.w791069 :: theorem w791069 [Fintype Γ] [Nonempty Γ] {L L' : w131897 → Δ} {V E : w131897 → Γ} (hL : Loc L) (hV : Loc V) (hE : w369767 E) (hi : Indep E L') : ∃ E' : w131897 → Γ, w369767 E' ∧ Indep E' L ∧ v780494 (fun ω => E' ω ≠ V ω) ≤ v780494
L159 theorem  w357961.w080701.v724198.w445814 :: theorem w445814 [Fintype Γ] {Z : w131897 → Δ} {V E₀ : w131897 → Γ} (hV : Loc V) (h₀ : w369767 E₀) (hi : Indep E₀ Z) (I : Finset v642603) : ∃ (E : w131897 → Γ) (U : Finset v642603), Disjoint I U ∧ w369767 E ∧ Indep E Z ∧ v780494 (f


---

## Assistant

_Thinking:_

Mapping probability API theorem names to descriptive identifiers while noting signature truncation and confidence levels.

_Thinking:_

Extending identifier mapping to additional probability theorems with confidence ratings.

_Thinking:_

Mapping additional probability and measure API lemmas with confidence ratings.

**Tool: shell**

**Input:**
```json
{
  "command": "python3 - << 'PY'\nimport sqlite3\ncon=sqlite3.connect('index/repo.sqlite'); con.row_factory=sqlite3.Row\nfor m in ['P.M50030','P.M89781','P.M71103']:\n    mm=con.execute(\"SELECT canonical_sha FROM modules WHERE module=?\",(m,)).fetchone()[0]\n    print(f\"\\n===== {m} =====\")\n    for r in con.execute(\"SELECT full_name,kind,line_no,signature FROM declarations WHERE defined_in_module=? AND defined_in_sha256=? ORDER BY line_no\", (m, mm)):\n        print(f\"L{r['line_no']} {r['kind']:8} {r['full_name']} :: {r['signature'][:210]}\")\nPY"
}
```


===== P.M50030 =====
L16 theorem  w357961.w080701.w352282.w660159 :: theorem w660159 {s : Finset σ} {u v : σ → X} (h : ∀ i ∈ s, u i = v i) : w381257 s u = w381257 s v
L19 theorem  w357961.w080701.w352282.w853008 :: theorem w853008 [DecidableEq σ] {a b : σ} (h : a ≠ b) (u : σ → X) : w381257 {a, b} u = u a ⊞₂ u b
L24 theorem  w357961.w080701.w352282.w540025 :: theorem w540025 (u : Fin 2 → X) : w381257 Finset.univ u = u 0 ⊞₂ u 1
L27 theorem  w357961.w080701.w352282.w131576 :: theorem w131576 {s : Finset σ} {u : σ → X} (h : ∀ i ∈ s, u i = 0) : w381257 s u = 0
L30 theorem  w357961.w080701.w352282.w191323 :: theorem w191323 {s : Finset σ} {a : σ} (ha : a ∈ s) {u : σ → X} (hu : ∀ i ∈ s, i ≠ a → u i = 0) : w381257 s u = u a
L46 theorem  w357961.w080701.w352282.w062227.w573246 :: theorem w062227.w573246 {𝒦 : Set X} (h : w062227 𝒦) {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦) (hd : d ∈ 𝒦) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d)
L51 theorem  w357961.w080701.w352282.w761187 :: theorem w761187 {𝒦 : Set X} (h : w062227 𝒦) {s : Finset σ} {u v : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦) (w573381 : ∀ i ∈ s, v i ∈ 𝒦) : w381257 s u ⊞₂ w381257 s v = w381257 s fun i => u i ⊞₂ v i
L63 theorem  w357961.w080701.w352282.w319931 :: theorem w319931 (ξ x : X) : w530770 ξ (x ⊞₂ ξ) = w530770 ξ x + w225675 ξ ^ 2
L70 theorem  w357961.w080701.w352282.w430003 :: theorem w430003 {n n' x y : X} (h : n ⊞₂ n' = 0) (hx : w530770 x n = 0 ∧ w530770 x n' = 0) (hy : w530770 y n = 0 ∧ w530770 y n' = 0) : w530770 (x ⊞₂ y) n = 0 ∧ w530770 (x ⊞₂ y) n' = 0
L78 theorem  w357961.w080701.w352282.w103199 :: theorem w103199 (u : ℕ → X) (N : ℕ) : (N + 1) * w225675 (w199037 u N) ≤ w225675 (w502595 u (N + 1))
L93 theorem  w357961.w080701.w352282.w745482 :: theorem w745482 {ξ : X} {P N : ℕ → X} (w224517 : ∀ i, N i ⊞₂ P i = 0) (hξ : ∀ i, w530770 ξ (N i) = 0 ∧ w530770 ξ (P i) = 0) (hN : ∀ i i', i' ≠ i → w530770 (N i') (N i) = 0 ∧ w530770 (N i') (P i) = 0) {C : ℝ} (h
L129 theorem  w357961.w080701.w352282.w632751 :: theorem w632751 {u v : ℕ → X} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : w199037 u N = w199037 v N
L137 theorem  w357961.w080701.w352282.w047611 :: theorem w047611 {a a' x : M.F} (h : w560912.w880964 a a') (hx : w560912.w746031 a a' x) : w903466.w478944 a a' x
L139 theorem  w357961.w080701.w352282.w309608 :: theorem w309608 {a a' : M.F} (h : w560912.w880964 a a') : w560912.w880964 a' a
L140 theorem  w357961.w080701.w352282.w543049 :: theorem w543049 {a a' : M.F} (h : w560912.w880964 a a') : w848504 {x | w560912.w746031 a a' x} where zero
L145 theorem  w357961.w080701.w352282.w269777 :: theorem w269777 (Ξ x : M.F) : w623087 Ξ x x
L146 theorem  w357961.w080701.w352282.w773520 :: theorem w773520 {Ξ x y : M.F} (h : w623087 Ξ x y) : w623087 Ξ y x
L147 theorem  w357961.w080701.w352282.w503970 :: theorem w503970 {Ξ x y z : M.F} (h : w623087 Ξ x y) (h' : w623087 Ξ y z) : w623087 Ξ x z
L149 theorem  w357961.w080701.w352282.w266286 :: theorem w266286 {Ξ x y : M.F} (h : w623087 Ξ x y) (c : ℝ≥0) : w623087 Ξ (c • x) (c • y)
L151 theorem  w357961.w080701.w352282.w036308 :: theorem w036308 {Ξ x y : M.F} {w264715 x' y' : M'.F} (h : ∀ t : ℝ≥0, dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) ≤ dist (x' ⊞₂ t • w264715) (y' ⊞₂ t • w264715)) : w831518 Ξ x y ≤ w831518 w264715 x' y'
L159 theorem  w357961.w080701.w352282.w078698 :: theorem w078698 {I : Finset v642603} {y : W.M.F} : (w036615.v114596 I).w662836 y ↔ w964890 I y
L161 theorem  w357961.w080701.w352282.w673262 :: theorem w673262 {I : Finset v642603} {y : W.M.F} : (w036615.v114596 I).w932892 W y ↔ w117804 W I y
L163 theorem  w357961.w080701.w352282.w953222 :: theorem w953222 (I : Finset v642603) : (w036615.v114596 I).v480196 W = w457746 W I
L164 theorem  w357961.w080701.w352282.w765380 :: theorem w765380 (g : w328301) {I J : Finset v642603} (h : Disjoint I J) : (w036615.mk g (I ∪ J)).v265048 ⟨g, I⟩ ⟨g, J⟩
L167 theorem  w357961.w080701.w352282.w670696 :: theorem w670696 {X : Type} [MulAction w328301 X] {B : w036615} {y : X} (hy : B.w662836 y) {γ : w328301} (h₁ : ∀ ω, B.v910903 (γ.1 ω) ω) (h₂ : ∀ a b, B.w511153 a b → B.w511153 (γ.1 a) (γ.1 b)) : γ • y = y
L188 theorem  w357961.w080701.w352282.w044284 :: theorem w044284 {B : w036615} {y : W.M.F} (h : B.w662836 y) : w903466.w478944 (B.top W) (B.v480196 W) y
L191 theorem  w357961.w080701.w352282.v431133 :: theorem v431133 (B : w036615) : B.v480196 W ⊞₂ B.top W = 0
L193 theorem  w357961.w080701.w352282.w437832 :: theorem w437832 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : w521195 x) (hx : v050344 Z x) (hy : v050344 Z' y) (hu : v050344 Z' u) : w530770 (x ⊞₂ y) u = w530770 y u
L198 theorem  w357961.w080701.w352282.w623948 :: theorem w623948 {I J : Finset v642603} (hd : Disjoint J I) {Ξ w801444 x y : W.M.F} (hN : w521195 w801444) (h₂ : w964890 J w801444) (w943557 : w964890 I Ξ) (hx : w964890 I x) (hy : w964890 I y) : w831518 (Ξ ⊞₂ w

===== P.M89781 =====
L19 abbrev   w357961.w080701.w339979 :: abbrev w339979 (d : v622112 A) (C : ℝ) : Prop
L21 structure w357961.w080701.IsRat :: structure IsRat (d : v622112 A) (y : A.M.F) (R B : ℝ) : Prop where fin : A.w152852 y mean : y.v463997 = 0 range : w032032 y R ht : d.D y ≤ B
L27 theorem  w357961.w080701.w997494 :: theorem w997494 (A : v746865) : A.tow058570.IsDense
L31 theorem  w357961.w080701.w280452 :: theorem w280452 (A : v746865) : v296260 (A.M.Sub Unit) = 1
L32 theorem  w357961.w080701.w484024 :: theorem w484024 (P) (g : w328301) (y : A.M.F) : A.w420401 P (g • y) = g • A.w420401 P y
L33 theorem  w357961.w080701.w194888 :: theorem w194888 (P) (y : A.M.F) : (A.w420401 P y).v463997 = y.v463997 ∧ w225675 (A.w420401 P y) = w225675 y
L35 theorem  w357961.w080701.w586893 :: theorem w586893 (P) (y z : A.M.F) : dist (A.w420401 P y) (A.w420401 P z) ≤ dist y z
L37 theorem  w357961.w080701.w570184 :: theorem w570184 (P) {y : A.M.F} {δ R : ℝ} : (w032032 y R → w032032 (A.w420401 P y) R) ∧ (w322661 y δ R → w322661 (A.w420401 P y) δ R)
L40 theorem  w357961.w080701.w405871 :: theorem w405871 (P) {Γ : Type} {Z : w131897 → Γ} (h : Loc Z) : A.w420401 P (w851296 A.tow058570 Z) = w851296 (A.res P) Z
L42 theorem  w357961.w080701.w292716 :: theorem w292716 (P) (I : Finset v642603) : A.w420401 P (w457746 A.tow058570 I) = w457746 (A.res P) I
L44 theorem  w357961.w080701.w122691 :: theorem w122691 {y : A.M.F} (h : A.w152852 y) : ∃ I, w964890 I y
L46 theorem  w357961.w080701.w518011 :: theorem w518011 {y : A.M.F} (h : y.v463997 = 0) : w521195 y
L49 theorem  w357961.w080701.w577488 :: private theorem w577488 (y : A.M.F) (c : ℝ) : d.D (y.v933416 c) = d.D y
L52 theorem  w357961.w080701.IsRat.mono :: theorem mono (h : IsRat d y R B) {R' B' : ℝ} (hR : R ≤ R') (hB : B ≤ B') : IsRat d y R' B'
L55 theorem  w357961.w080701.IsRat.v665726 :: theorem v665726 (hA : w339979 d C) : IsRat d 0 0 0
L57 theorem  w357961.w080701.IsRat.g :: theorem g (hA : w339979 d C) (h : IsRat d y R B) (g : w328301) : IsRat d (g • y) R B
L59 theorem  w357961.w080701.IsRat.smul :: theorem smul (hA : w339979 d C) (h : IsRat d y R B) (c : ℝ≥0) : IsRat d (c • y) (c * R) (c * B)
L63 theorem  w357961.w080701.IsRat.w219048 :: theorem w219048 (hA : w339979 d C) (h : A.w152852 y) (hR : w032032 y R) : IsRat d y.w219048 (R + |y.v463997|) (d.D y)
L65 theorem  w357961.w080701.IsRat.v311397 :: theorem v311397 (hA : w339979 d C) (h : IsRat d y R B) (a : ℝ≥0) : IsRat d (y.v311397 a).w219048 (a + |(y.v311397 a).v463997|) B
L68 theorem  w357961.w080701.IsRat.v189190 :: theorem v189190 (hA : w339979 d C) (h : IsRat d y R B) {δ R' : ℝ} (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') : ∃ w, A.w152852 w ∧ w322661 w δ R' ∧ d.D w ≤ B ∧ dist w y ≤ 2 * δ ∧ |w.v463997| ≤ 2 * δ
L90 theorem  w357961.w080701.w952344 :: theorem w952344 (hA : w339979 d C) {z : A.M.F} (h : A.w152852 z) {ϑ : ℝ} (w370961 : 0 < ϑ) {r : ℕ} (hz : w322661 z ϑ (r * ϑ)) : (∀ a, A.w152852 (w560912.v777704 (z.step a))) ∧ ϑ * ∑ v : Fin (2 * r), d.D (w56091
L104 theorem  w357961.w080701.w334004 :: theorem w334004 (hA : w339979 d C) {y z : A.M.F} {R R' B B' δ S : ℝ} (hy : IsRat d y R B) (hz : IsRat d z R' B') (hδ : 0 < δ) (hR : R + 2 * δ ≤ S) (hR' : R' + 2 * δ ≤ S) : ∃ (y' z' : A.M.F) (f : Nat.Primes → ℝ)

===== P.M71103 =====
L17 theorem  w357961.w560912.w773476 :: theorem w773476 (x y : w560912 L) (c : ℝ) : w663959 (x.v933416 c) y = (w663959 x y).map fun p => (p.1 + c, p.2)
L25 theorem  w357961.w560912.w873038 :: private theorem w873038 (a : ℝ) {f g : ℝ × ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) : Measurable fun p : ℝ × ℝ => if a ≤ p.1 then f p else g p
L29 theorem  w357961.w560912.w648317 :: theorem w648317 (x y : w560912 L) (a : ℝ) : w663959 (v777704 (x.step a)) y = (w663959 x y).map fun p => (if a ≤ p.1 then 1 else 0, p.2)
L49 theorem  w357961.w560912.w858248 :: theorem w858248 (x y : w560912 L) : x.v463997 = ∫ p, p.1 ∂w663959 x y
L52 theorem  w357961.w560912.w734201 :: theorem w734201 (x y : w560912 L) : y.v463997 = ∫ p, p.2 ∂w663959 x y
L55 theorem  w357961.w560912.w811940 :: theorem w811940 (x y : w560912 L) : Integrable (fun p : ℝ × ℝ => p.1) (w663959 x y)
L57 theorem  w357961.w560912.w495244 :: theorem w495244 (x y : w560912 L) : Integrable (fun p : ℝ × ℝ => p.2) (w663959 x y)
L59 theorem  w357961.w560912.w074202 :: theorem w074202 (x y : w560912 L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (w663959 x y)
L62 theorem  w357961.w560912.w129695 :: theorem w129695 (x y : w560912 L) (c : ℝ) : w530770 (x.v933416 c) y = w530770 x y + c * y.v463997
L67 theorem  w357961.w560912.w744319 :: theorem w744319 (x y : w560912 L) (c : ℝ) : w530770 x (y.v933416 c) = w530770 x y + c * x.v463997
L70 theorem  w357961.w560912.w787464 :: theorem w787464 (c : ℝ) : (0 : w560912 L).v933416 c = const c
L73 theorem  w357961.w560912.w120078 :: theorem w120078 (c : ℝ) (y : w560912 L) : w530770 (const c) y = c * y.v463997
L76 theorem  w357961.w560912.w669734 :: theorem w669734 (x : w560912 L) (c : ℝ) : (x.v933416 c).v463997 = x.v463997 + c * v296260 L
L80 theorem  w357961.w560912.w745794 :: theorem w745794 : (0 : w560912 L).v463997 = 0
L83 theorem  w357961.w560912.w727818 :: theorem w727818 (c : ℝ) : (const c : w560912 L).v463997 = c * v296260 L
L86 theorem  w357961.w560912.w064075 :: theorem w064075 (t : ℝ≥0) (x : w560912 L) : (t • x).v463997 = t * x.v463997
L89 theorem  w357961.w560912.w315221 :: theorem w315221 (x y : w560912 L) (a : ℝ) : w530770 (v777704 (x.step a)) y = ∫ p, (if a ≤ p.1 then p.2 else 0) ∂w663959 x y
L94 theorem  w357961.w560912.w470132 :: theorem w470132 (S : L) : (v777704 S).step 1 = S
L96 theorem  w357961.w560912.w011712 :: theorem w011712 (x y : w560912 L) (a b : ℝ) : w530770 (v777704 (x.step a)) (v777704 (y.step b)) = val (x.step a ⊓ y.step b)
L111 theorem  w357961.w560912.w229852 :: theorem w229852 (S T : L) : w530770 (v777704 S) (v777704 T) = val (S ⊓ T)
L114 theorem  w357961.w560912.w226703 :: theorem w226703 : v777704 (⊤ : L) = const 1
L117 theorem  w357961.w560912.w390320 :: theorem w390320 : v777704 (⊥ : L) = 0
L120 theorem  w357961.w560912.w489059 :: theorem w489059 (S : L) : (v777704 S).v463997 = val S
L123 theorem  w357961.w560912.w626534 :: theorem w626534 (S : L) : w225675 (v777704 S) ^ 2 = val S
L125 theorem  w357961.w560912.w748461 :: theorem w748461 (x : w560912 L) : w225675 x ^ 2 = ∫ a, a ^ 2 ∂x.v008408
L134 theorem  w357961.w560912.w311355 :: theorem w311355 {L' : Type*} [w694147 L'] (f : L →o L') (w573381) (ht) (x : w560912 L) : (v470658 f w573381 ht x).v008408 = x.v008408
L137 theorem  w357961.w560912.w274516 :: theorem w274516 {L' : Type*} [w694147 L'] (f : L →o L') (w573381) (ht) (x : w560912 L) : (v470658 f w573381 ht x).v463997 = x.v463997
L140 theorem  w357961.w560912.w269363 :: theorem w269363 {L' : Type*} [w694147 L'] (f : L →o L') (w573381) (ht) (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b) (x y : w560912 L) : dist (v470658 f w573381 ht x) (v470658 f w573381 ht y) = dist x y
L144 theorem  w357961.w560912.w600814 :: theorem w600814 (x y : w560912 L) (c : ℝ) : dist (x.v933416 c) (y.v933416 c) = dist x y
L150 theorem  w357961.w560912.w323513 :: theorem w323513 {x : w560912 L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) : ∀ᵐ a ∂x.v008408, a ∈ Icc (-R) R
L166 theorem  w357961.w560912.w757145 :: theorem w757145 {x : w560912 L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) : w225675 x ^ 2 ≤ R ^ 2 * v296260 L
L172 theorem  w357961.w560912.w350915 :: private theorem w350915 (x y : w560912 L) (a b : ℝ) : Integrable (fun q : ℝ × ℝ × ℝ => if q.1 ≤ q.2.1 then q.2.2 else 0) ((volume.restrict (Ioc a b)).prod (w663959 x y))
L181 theorem  w357961.w560912.w864124 :: theorem w864124 (x y : w560912 L) (a b : ℝ) : IntervalIntegrable (fun c => w530770 (v777704 (x.step c)) y) volume a b
L186 theorem  w357961.w560912.w727992 :: theorem w727992 {x : w560912 L} {R : ℝ} (hR : 0 ≤ R) (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) (y : w560912 L) : w530770 x y = -R * y.v463997 + ∫ a in -R..R, w530770 (v777704 (x.step a)) y


---

## Assistant

_Thinking:_

Mapping joint law API identifiers to measure theory operations and dependencies.

_Thinking:_

Extending the mapping to box-sum lemmas and orthogonality properties.

---

## User

continue

---

## Assistant

_Thinking:_



Continuing the batch. First the remaining w357961 modules I haven't fully read, plus the definition of `w036615` (used across the random-element hubs).



**Tool: shell**

**Input:**
```json
{
  "command": "python3 - << 'PY'\nimport sqlite3\ncon=sqlite3.connect('index/repo.sqlite'); con.row_factory=sqlite3.Row\nprint(\"== w036615 definition ==\")\nfor r in con.execute(\"SELECT full_name,kind,defined_in_module,line_no,signature FROM declarations WHERE base_name='w036615' AND kind IN ('structure','def') ORDER BY defined_in_module LIMIT 6\"):\n    print(r['full_name'], r['kind'], r['defined_in_module'], r['line_no'], \"::\", r['signature'][:400])\nprint(\"\\n== w131897 / w328301 / w024773 / w684569 definitions ==\")\nfor leaf in ['w131897','w328301','w024773','w684569','w050344','w610132']:\n    r=con.execute(\"SELECT full_name,kind,defined_in_module,line_no,signature FROM declarations WHERE base_name=? AND kind IN ('def','abbrev','structure','class') ORDER BY defined_in_module LIMIT 2\", (leaf,)).fetchall()\n    for x in r: print(leaf, \"->\", x['full_name'], x['kind'], x['defined_in_module'], x['line_no'], \"::\", x['signature'][:260])\nfor m in ['P.M28137','P.M44118','P.M14500','P.M81211','P.M58801']:\n    mm=con.execute(\"SELECT canonical_sha FROM modules WHERE module=?\",(m,)).fetchone()[0]\n    rows=list(con.execute(\"SELECT full_name,kind,line_no,signature FROM declarations WHERE defined_in_module=? AND defined_in_sha256=? ORDER BY line_no\", (m, mm)))\n    print(f\"\\n===== {m} ({len(rows)}) =====\")\n    for r in rows:\n        if m=='P.M28137' and r['line_no'] <= 140: continue\n        print(f\"L{r['line_no']} {r['kind']:8} {r['full_name']} :: {r['signature'][:200]}\")\nPY"
}
```

== w036615 definition ==
w357961.w560388.w846893.w458571.w036615 structure P.M14463 15 :: structure w036615 (F : w889322 K A (v973332 dep → ℕ)) (D : ℕ) (n : v973332 dep → ℕ → A) : Prop where mem : ∀ β i, n β i ∈ F.G (· = Pi.single β (p ^ i)) nil : ∀ β i, n β i ^ p ^ (β.1.2 + 1) = 0 cut : ∀ β : v973332 dep, ∀ x ∈ F.G fun w => p ^ (D + β.1.2 + 1) ≤ w β, x = 0
w357961.w560388.w846893.w458571.w036615 structure P.M14463 15 :: structure w036615 (F : w889322 K A (v973332 dep → ℕ)) (D : ℕ) (n : v973332 dep → ℕ → A) : Prop where mem : ∀ β i, n β i ∈ F.G (· = Pi.single β (p ^ i)) nil : ∀ β i, n β i ^ p ^ (β.1.2 + 1) = 0 cut : ∀ β : v973332 dep, ∀ x ∈ F.G fun w => p ^ (D + β.1.2 + 1) ≤ w β, x = 0
w810138.w527224.w036615 def P.M20259 63 :: def w036615 {d e : Type} (S : Set (w052118 (g + g) d e)) (Γ : Subgroup (w467740 (g + g))) (ρ : Bool → Γ →* w467740 g) : Prop
w357961.w080701.w036615 structure P.M27058 56 :: structure w036615 where g : w328301 I : Finset v642603
w675311.K.w036615 def P.M51818 39 :: def w036615 (κ : ι → Λ) (g : Matrix ι ι R) : Prop
w920300.w402820.w036615 def P.M80369 48 :: def w036615 (Q : σ → ℕ) : Pl ⊕ w776805 → Type

== w131897 / w328301 / w024773 / w684569 definitions ==
w131897 -> w733392.w556726.w047935.w131897 def P.M05895 18 :: def w131897 (J : Finset (Fin 4)) (K : ℕ) : Submodule ℂ w704041
w131897 -> w581521.w556393.w131897 def P.M06019 57 :: def w131897 (E₀ : w387038 e) : Set (U.S →+* e.W)
w328301 -> w357961.w080701.w328301 abbrev P.M27058 14 :: abbrev w328301
w024773 -> w387988.w206840.w024773 def P.M24409 22 :: def w024773 {α : Type} [PseudoMetricSpace α] (g : ℕ) (p q : α) : Prop
w684569 -> w387988.w206840.w684569 def P.M24409 15 :: def w684569 (g : ℕ) (q : ℚ) : Prop
w050344 -> w387988.w050344 def P.M70882 15 :: noncomputable def w050344 (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ) : ℝ
w050344 -> w387988.w050344 def P.M70882 15 :: noncomputable def w050344 (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ) : ℝ
w610132 -> w357961.w080701.w610132 def P.M28661 188 :: def w610132 (y : X) : Prop
w610132 -> w357961.w080701.w610132 def P.M28661 130 :: def w610132 (y : X) : Prop

===== P.M28137 (67) =====
L143 theorem  w357961.w560388.w846893.w595802 :: theorem w595802 (h : Q ∈ w548977 p dep K ω γ) (k : ℕ) : Q ^ k ∈ w548977 p dep K ω (k * γ)
L154 theorem  w357961.w560388.w846893.w834211 :: private theorem w834211 {I a : v174850 dep} (ha : a ∈ (D p K I Q).support) (ω : ι → ℝ) : ∃ b ∈ Q.support, v957260 p ω a = v957260 p ω b - v957260 p ω I
L161 theorem  w357961.w560388.w846893.w089147 :: private theorem w089147 (hω : ∀ l, 0 ≤ ω l) {y : w300491 p ι K} {a : v174850 dep} (ha : a ∈ (v159054 dep K y Q).support) : ∃ b ∈ Q.support, v957260 p ω a ≤ v957260 p ω b
L171 theorem  w357961.w560388.w846893.w606490 :: private theorem w606490 {y : w300491 p ι K} (hy : ∀ l, ω l ≠ 0 → y l = 0) {a : v174850 dep} (ha : a ∈ (v159054 dep K y Q).support) : ∃ b ∈ Q.support, v957260 p ω a = v957260 p ω b
L181 theorem  w357961.w560388.w846893.w780248 :: theorem w780248 (I : v174850 dep) (h : Q ∈ w271546 p dep K ω γ) : D p K I Q ∈ w271546 p dep K ω (γ - v957260 p ω I)
L185 theorem  w357961.w560388.w846893.w168005 :: theorem w168005 (I : v174850 dep) (h : Q ∈ w548977 p dep K ω γ) : D p K I Q ∈ w548977 p dep K ω (γ - v957260 p ω I)
L189 theorem  w357961.w560388.w846893.w987774 :: theorem w987774 (hω : ∀ l, 0 ≤ ω l) (y : w300491 p ι K) (h : Q ∈ w240864 p dep K ω γ) : v159054 dep K y Q ∈ w240864 p dep K ω γ
L195 theorem  w357961.w560388.w846893.w391810 :: private theorem w391810 {y : w300491 p ι K} : Q ∈ w084218 dep K y ω γ ↔ v159054 dep K y Q ∈ w518310 p dep K ω γ
L197 theorem  w357961.w560388.w846893.w162881 :: theorem w162881 {y : w300491 p ι K} : Q ∈ w084218 dep K y ω γ ↔ ∀ I : v174850 dep, v957260 p ω I ≤ γ → ev K dep y (D p K I Q) = 0
L202 theorem  w357961.w560388.w846893.w290997 :: theorem w290997 : w084218 dep K (0 : w300491 p ι K) ω γ = w518310 p dep K ω γ
L205 theorem  w357961.w560388.w846893.w270185 :: theorem w270185 (hω : ∀ l, 0 ≤ ω l) {y : w300491 p ι K} (h : Q ∈ w084218 dep K y ω γ) (R : v129527 K dep) : Q * R ∈ w084218 dep K y ω γ
L209 theorem  w357961.w560388.w846893.w080979 :: theorem w080979 {y : w300491 p ι K} (I : v174850 dep) (h : Q ∈ w084218 dep K y ω γ) : D p K I Q ∈ w084218 dep K y ω (γ - v957260 p ω I)
L216 theorem  w357961.w560388.w846893.w966009 :: private theorem w966009 {y y' : w300491 p ι K} (h : ∀ l, ω l ≠ 0 → WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) : w084218 dep K y ω γ ≤ w084218 dep K y' ω γ
L232 theorem  w357961.w560388.w846893.w958461 :: theorem w958461 {y y' : w300491 p ι K} (h : ∀ l, ω l ≠ 0 → WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) : w084218 dep K y ω γ = w084218 dep K y' ω γ
L236 theorem  w357961.w560388.w846893.w844465 :: theorem w844465 {y : w300491 p ι K} {ω₁ ω₂ : ι → ℝ} (h₂ : ∀ l, 0 ≤ ω₂ l) (hω : ∀ l, ω l ≤ ω₁ l + ω₂ l) (h : Q ∈ w084218 dep K y ω (γ + γ')) (h' : Q ∈ w240864 p dep K ω₂ γ') : Q ∈ w084218 dep K y ω₁ γ
L245 def      w357961.w560388.w846893.w544844 :: def w544844 (n : ℕ) (T : Finset ι) (v : v973332 dep) : ℕ
L248 theorem  w357961.w560388.w846893.w965482 :: theorem w965482 {n : ℕ} (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : v174850 dep) : (Finsupp.weight (w544844 p n T) a : ℝ) * p = v957260 p (w502878 T) a * (p : ℝ) ^ n
L265 def      w357961.w560388.w846893.w100584 :: def w100584 (n : ℕ) (T : Finset ι) : w548559.w560912 (v129527 K dep)
L268 def      w357961.w560388.w846893.w039200 :: def w039200 (n : ℕ) (T : Finset ι) (y : w300491 p ι K) : w548559.w560912 (v129527 K dep) where F x
L275 theorem  w357961.w560388.w846893.w588342 :: private theorem w588342 (l : ι) {j : ℕ} (hj : j < dep l) : (w317477 p dep K l).coeff j = X (⟨(l, j), hj⟩ : v973332 dep)
L280 theorem  w357961.w560388.w846893.w793526 :: private theorem w793526 (n : ℕ) (T : Finset ι) (l : ι) {j : ℕ} (hj : j < dep l) : (w544844 p n T (⟨(l, j), hj⟩ : v973332 dep) : ℤ) = (if l ∈ T then (p : ℤ) ^ (n - dep l) else 0) * (p : ℤ) ^ j
L286 theorem  w357961.w560388.w846893.w278581 :: theorem w278581 {n : ℕ} (T : Finset ι) (l : ι) (m : ℕ) : w548559.w265716 (w100584 p dep K n T) (if l ∈ T then (p : ℤ) ^ (n - dep l) else 0) m (w317477 p dep K l)
L297 theorem  w357961.w560388.w846893.w101100 :: private theorem w101100 (y : w300491 p ι K) (l : ι) {j : ℕ} (hj : j < dep l) : v159054 dep K y ((w317477 p dep K l - w300491.map (C : K →+* v129527 K dep) y l).coeff j) = X (⟨(l, j), hj⟩ : v973332 dep
L314 theorem  w357961.w560388.w846893.w651624 :: theorem w651624 {n : ℕ} (T : Finset ι) (y : w300491 p ι K) (l : ι) {m : ℕ} (hm : m < dep l) : w548559.w265716 (w039200 dep K n T y) (if l ∈ T then -(p : ℤ) ^ (n - dep l) else 0) m (w317477 p dep K l -
L330 theorem  w357961.w560388.w846893.w186963 :: private theorem w186963 (g : ι → ℤ) (a : v174850 dep) : Finsupp.weight (fun v : v973332 dep => g v.1.1 * (p : ℤ) ^ v.1.2) a = ∑ l, g l * (w731930 p a l : ℤ)
L345 theorem  w357961.w560388.w846893.w566167 :: theorem w566167 {S : Type} [CommRing S] [Algebra K S] (Φ : w548559.w560912 S) (hm : Monotone Φ.F) (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : w300491 p ι S} {g : ι → ℤ} (hz : ∀ l, ∀ j < dep l, (z l)
L357 theorem  w357961.w560388.w846893.w880217 :: theorem w880217 (N : ℝ) : Module.Finite K (w722469 p dep K N)
L366 def      w357961.w560388.w846893.w749805 :: def w749805 (N : ℝ) (b : Submodule K (w461399 p dep K N)) : Submodule K (v129527 K dep)
L369 theorem  w357961.w560388.w846893.w073237 :: theorem w073237 (M : Submodule K (v129527 K dep)) : w749805 p dep K N (w181772 p dep K N M) = M ⊓ w722469 p dep K N
L371 theorem  w357961.w560388.w846893.w125098 :: theorem w125098 (a b : Submodule K (w461399 p dep K N)) : w749805 p dep K N (a ⊔ b) = w749805 p dep K N a ⊓ w749805 p dep K N b
L375 theorem  w357961.w560388.w846893.w009985 :: private theorem w009985 {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V] (a b : Submodule K (Module.Dual K V)) : (a ⊓ b).dualCoannihilator = a.dualCoannihilator ⊔ b.dualCoannihilator
L381 theorem  w357961.w560388.w846893.w831546 :: theorem w831546 (a b : Submodule K (w461399 p dep K N)) : w749805 p dep K N (a ⊓ b) = w749805 p dep K N a ⊔ w749805 p dep K N b
L384 theorem  w357961.w560388.w846893.w742792 :: theorem w742792 {a b : Submodule K (w461399 p dep K N)} : a ≤ b ↔ w749805 p dep K N b ≤ w749805 p dep K N a
L389 theorem  w357961.w560388.w846893.w732011 :: private theorem w732011 (b : Submodule K (w461399 p dep K N)) : Module.Finite K (w749805 p dep K N b)
L392 theorem  w357961.w560388.w846893.w816318 :: private theorem w816318 (b : Submodule K (w461399 p dep K N)) : Module.finrank K b + Module.finrank K (w749805 p dep K N b) = Module.finrank K (w722469 p dep K N)
L396 theorem  w357961.w560388.w846893.w222513 :: theorem w222513 {a b : Submodule K (w461399 p dep K N)} {M : Submodule K (v129527 K dep)} (hb : M ≤ w749805 p dep K N b) (ha : Disjoint M (w749805 p dep K N a)) : Module.finrank K M + Module.finrank K
L411 theorem  w357961.w560388.w846893.w152538 :: private theorem w152538 [DecidableEq ι] (γ : ℝ) : ∃ (w : v973332 dep → ℕ) (s : ℕ), ∀ Q : v129527 K dep, Q ∈ w518310 p dep K 1 γ ↔ w548559.w423888 w s Q
L425 theorem  w357961.w560388.w846893.w397400 :: theorem w397400 [DecidableEq ι] {y : w300491 p ι K} {F Q : v129527 K dep} {γ : ℝ} (hF : ev K dep y F ≠ 0) (h : F * Q ∈ w084218 dep K y 1 γ) : Q ∈ w084218 dep K y 1 γ

===== P.M44118 (42) =====
L16 theorem  w357961.w560388.w846893.w695311 :: theorem w695311 (z : w300491 p ι S) (v : v973332 dep) : ev K dep z (X v) = (z v.1.1).coeff v.1.2
L18 theorem  w357961.w560388.w846893.w480998 :: theorem w480998 {z z' : w300491 p ι S} (h : ∀ l, WittVector.truncate (dep l) (z l) = WittVector.truncate (dep l) (z' l)) : ev K dep z = ev K dep z'
L25 theorem  w357961.w560388.w846893.w968919 :: theorem w968919 (φ : S →ₐ[K] S') (z : w300491 p ι S) (Q : v129527 K dep) : φ (ev K dep z Q) = ev K dep (w300491.map (φ : S →+* S') z) Q
L33 theorem  w357961.w560388.w846893.w300491.v984210 :: theorem w300491.v984210 (f : S →+* S') (x y : w300491 p ι S) : w300491.map f (x + y) = w300491.map f x + w300491.map f y
L37 theorem  w357961.w560388.w846893.w300491.w117707 :: theorem w300491.w117707 (f : S →+* S') (z : ι → ℤ) : w300491.map f (w664217 p S z) = w664217 p S' z
L41 theorem  w357961.w560388.w846893.w920867 :: theorem w920867 (z : w300491 p ι S) (l : ι) : WittVector.truncate (dep l) (w300491.map (ev K dep z : v129527 K dep →+* S) (w317477 p dep K) l) = WittVector.truncate (dep l) (z l)
L48 theorem  w357961.w560388.w846893.w323136 :: theorem w323136 (Q : v129527 K dep) : ev K dep (w317477 p dep K) Q = Q
L55 theorem  w357961.w560388.w846893.w558381 :: theorem w558381 (Q : v129527 K dep) : ev K dep (0 : w300491 p ι K) Q = constantCoeff Q
L63 theorem  w357961.w560388.w846893.w049429 :: theorem w049429 [CharP S p] {z z' : ι → ℤ} {l : ι} {n : ℕ} (h : z l ≡ z' l [ZMOD (p : ℤ) ^ n]) : WittVector.truncate n (w664217 p S z l) = WittVector.truncate n (w664217 p S z' l)
L75 theorem  w357961.w560388.w846893.w657135 :: theorem w657135 (z : ι → ℤ) (l : ι) : (w664217 p S z l).coeff 0 = (z l : S)
L78 theorem  w357961.w560388.w846893.w258541 :: theorem w258541 (I : v174850 dep) (Q : v129527 K dep) : D p K I Q = (w073250 p dep K Q).coeff I
L80 theorem  w357961.w560388.w846893.w300491.v708928 :: private theorem w300491.v708928 {A B E : Type} [CommRing A] [CommRing B] [CommRing E] (g : B →+* E) (f : A →+* B) (z : w300491 p ι A) : w300491.map g (w300491.map f z) = w300491.map (g.comp f) z
L86 theorem  w357961.w560388.w846893.w300491.v558892 :: private theorem w300491.v558892 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : w300491.map f (0 : w300491 p ι A) = 0
L91 theorem  w357961.w560388.w846893.w171339 :: private theorem w171339 {A B : Type} [CommRing A] [CommRing B] (f : v129527 A dep →+* v129527 B dep) (hf : ∀ v, f (X v) = X v) : w300491.map f (w317477 p dep A) = w317477 p dep B
L101 theorem  w357961.w560388.w846893.w383494 :: private theorem w383494 (Q : v129527 K dep) : ev K dep (w317477 p dep S) Q = MvPolynomial.map (algebraMap K S) Q
L109 def      w357961.w560388.w846893.v908891 :: private def v908891 (x η : w300491 p ι S) : v129527 (v129527 K dep) dep →ₐ[K] S
L112 theorem  w357961.w560388.w846893.w096700 :: private theorem w096700 (x η : w300491 p ι S) (Q : v129527 K dep) : v908891 dep K x η (w073250 p dep K Q) = ev K dep (x + η) Q
L123 theorem  w357961.w560388.w846893.w298064 :: private theorem w298064 (x η : w300491 p ι S) (I : v174850 dep) (R : v129527 K dep) : v908891 dep K x η (monomial I R) = ev K dep x R * ev K dep η (monomial I 1)
L129 theorem  w357961.w560388.w846893.w080302 :: private theorem w080302 (x η : w300491 p ι S) {G : v129527 (v129527 K dep) dep} {s : Finset (v174850 dep)} (hs : G.support ⊆ s) : v908891 dep K x η G = ∑ I ∈ s, ev K dep x (G.coeff I) * ev K dep η (mo
L137 theorem  w357961.w560388.w846893.v393700 :: theorem v393700 (x η : w300491 p ι S) (Q : v129527 K dep) {s : Finset (v174850 dep)} (hs : (w073250 p dep K Q).support ⊆ s) : ev K dep (x + η) Q = ∑ I ∈ s, ev K dep x (D p K I Q) * ev K dep η (monomia
L142 theorem  w357961.w560388.w846893.w772152 :: private theorem w772152 (x : w300491 p ι S) (I : v174850 dep) (Q : v129527 K dep) : (ev K dep (w300491.map (C : S →+* v129527 S dep) x + w317477 p dep S) Q).coeff I = ev K dep x (D p K I Q)
L157 theorem  w357961.w560388.w846893.w379477 :: theorem w379477 : D p K (0 : v174850 dep) = 1
L168 theorem  w357961.w560388.w846893.w797683 :: theorem w797683 (I : v174850 dep) (Q : v129527 K dep) : constantCoeff (D p K I Q) = Q.coeff I
L171 theorem  w357961.w560388.w846893.w079083 :: theorem w079083 [DecidableEq ι] (I : v174850 dep) (Q R : v129527 K dep) : D p K I (Q * R) = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I, D p K q.1 Q * D p K q.2 R
L176 theorem  w357961.w560388.w846893.w166669 :: theorem w166669 [DecidableEq ι] {I a : v174850 dep} {Q : v129527 K dep} (ha : a ∈ (D p K I Q).support) : ∃ b ∈ Q.support, w731930 p b = w731930 p a + w731930 p I
L180 theorem  w357961.w560388.w846893.w440747 :: theorem w440747 [Finite ι] [DecidableEq ι] (w : ι → ℕ) : {a : v174850 dep | w731930 p a = w}.Finite
L186 theorem  w357961.w560388.w846893.w777844 :: private theorem w777844 (I J : v174850 dep) (Q : v129527 K dep) {s : Finset (v174850 dep)} (hs : (w073250 p dep K Q).support ⊆ s) : D p K I (D p K J Q) = ∑ L ∈ s, (D p K J (monomial L 1)).coeff I • D 
L199 theorem  w357961.w560388.w846893.w303987 :: private theorem w303987 (I J : v174850 dep) (R : v129527 K dep) : (D p K J R).coeff I = (D p K I R).coeff J
L213 theorem  w357961.w560388.w846893.w934202 :: theorem w934202 [Finite ι] [DecidableEq ι] (I J : v174850 dep) : D p K I * D p K J = ∑ L ∈ (w440747 (p
L228 theorem  w357961.w560388.w846893.w424485 :: theorem w424485 (I J : v174850 dep) : Commute (D p K I) (D p K J)
L233 theorem  w357961.w560388.w846893.w308340 :: theorem w308340 {A : Type} [CommRing A] (f : K →+* A) (I : v174850 dep) (Q : v129527 K dep) : D p A I (MvPolynomial.map f Q) = MvPolynomial.map f (D p K I Q)
L242 theorem  w357961.w560388.w846893.w649195 :: theorem w649195 (y : w300491 p ι K) (x : w300491 p ι S) (Q : v129527 K dep) : ev K dep x (v159054 dep K y Q) = ev K dep (w300491.map (algebraMap K S) y + x) Q
L249 theorem  w357961.w560388.w846893.w540329 :: theorem w540329 : v159054 dep K (0 : w300491 p ι K) = AlgHom.id K _
L254 theorem  w357961.w560388.w846893.w150186 :: theorem w150186 (y y' : w300491 p ι K) (Q : v129527 K dep) : v159054 dep K (y + y') Q = v159054 dep K y (v159054 dep K y' Q)
L259 theorem  w357961.w560388.w846893.w111345 :: theorem w111345 {y y' : w300491 p ι K} (h : ∀ l, WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) : v159054 dep K y = v159054 dep K y'
L268 theorem  w357961.w560388.w846893.w047974 :: theorem w047974 (y : w300491 p ι K) (I : v174850 dep) (Q : v129527 K dep) : (v159054 dep K y Q).coeff I = ev K dep y (D p K I Q)
L272 theorem  w357961.w560388.w846893.w461848 :: theorem w461848 (y : w300491 p ι K) (I : v174850 dep) (Q : v129527 K dep) : v159054 dep K y (D p K I Q) = D p K I (v159054 dep K y Q)
L277 theorem  w357961.w560388.w846893.w663388 :: theorem w663388 [DecidableEq ι] {y : w300491 p ι K} {a : v174850 dep} {Q : v129527 K dep} (ha : a ∈ (v159054 dep K y Q).support) : ∃ b ∈ Q.support, (∀ l, w731930 p a l ≤ w731930 p b l) ∧ ∀ l, y l = 0 
L294 theorem  w357961.w560388.w846893.w794605 :: theorem w794605 [DecidableEq ι] (v u : v973332 dep) : (u = v → D p K (Finsupp.single v 1) (X u) = 1) ∧ (u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2 → D p K (Finsupp.single v 1) (X u) = 0) ∧ D p K (Finsupp.single v 
L311 theorem  w357961.w560388.w846893.w240751 :: private theorem w240751 [DecidableEq ι] (v : v973332 dep) (Q R : v129527 K dep) : D p K (Finsupp.single v 1) (Q * R) = D p K (Finsupp.single v 1) Q * R + Q * D p K (Finsupp.single v 1) R
L317 theorem  w357961.w560388.w846893.w755816 :: theorem w755816 [Finite ι] [DecidableEq ι] (v : v973332 dep) (Q : v129527 K dep) : D p K (Finsupp.single v 1) Q = ∑ u : v973332 dep, D p K (Finsupp.single v 1) (X u) * pderiv u Q
L340 theorem  w357961.w560388.w846893.w279293 :: theorem w279293 [Finite ι] [DecidableEq ι] {l : ι} {Q : v129527 K dep} (h : ∀ v : v973332 dep, v.1.1 = l → D p K (Finsupp.single v 1) Q = 0) (v : v973332 dep) (w573381 : v.1.1 = l) : pderiv v Q = 0

===== P.M14500 (6) =====
L12 def      w357961.w560388.w846893.w711854.v538665 :: def v538665 (l : ι) (i : ℕ) (h : i < dep l) : v973332 dep
L14 theorem  w357961.w560388.w846893.w711854.w376960 :: theorem w376960 {u v : v973332 dep} (h₁ : u.1.1 = v.1.1) (h₂ : u.1.2 = v.1.2) : u = v
L17 theorem  w357961.w560388.w846893.w711854.w181528 :: theorem w181528 {l : ι} {i : ℕ} (h : i < dep l) : (w317477 p dep K l).coeff i = X (v538665 l i h)
L21 theorem  w357961.w560388.w846893.w711854.w995281 :: theorem w995281 (v : v973332 dep) : (w317477 p dep K v.1.1).coeff v.1.2 = X v
L26 theorem  w357961.w560388.w846893.w711854.w252844 :: theorem w252844 (v : v973332 dep) : w073250 p dep K (X v) = (WittVector.map (C : v129527 K dep →+* v129527 (v129527 K dep) dep) (w317477 p dep K v.1.1) + w317477 p dep (v129527 K dep) v.1.1).coeff v.1
L32 theorem  w357961.w560388.w846893.w711854.w763967 :: theorem w763967 {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} : WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j

===== P.M81211 (25) =====
L12 def      w357961.w560388.w846893.w270500.w405203 :: def w405203 (φ : κ → ι) (h : ∀ k, w103486 k = dep (φ k)) (v : v973332 w103486) : v973332 dep
L18 theorem  w357961.w560388.w846893.w270500.w195429 :: theorem w195429 : ev K w103486 (fun k => w317477 p dep K (φ k)) = rename (w405203 φ h)
L24 theorem  w357961.w560388.w846893.w270500.w023259 :: theorem w023259 (k : κ) : WittVector.map (rename (w405203 φ h) : v129527 K w103486 →ₐ[K] v129527 K dep).toRingHom (w317477 p w103486 K k) = w317477 p dep K (φ k)
L34 theorem  w357961.w560388.w846893.w270500.w772912 :: theorem w772912 (ω : ι → ℝ) (a : v174850 w103486) : v957260 p ω (Finsupp.mapDomain (w405203 φ h) a) = v957260 p (fun k => ω (φ k)) a
L44 theorem  w357961.w560388.w846893.w270500.w682818 :: theorem w682818 {ω : ι → ℝ} {γ : ℝ} {Q : v129527 K w103486} (hQ : Q ∈ w271546 p w103486 K (fun k => ω (φ k)) γ) : rename (w405203 φ h) Q ∈ w271546 p dep K ω γ
L56 theorem  w357961.w560388.w846893.w270500.w221478 :: theorem w221478 (v : v973332 dep) (k : ℕ) : v957260 p ω (Finsupp.single v k) = k * (ω v.1.1 * w269440 p v)
L59 theorem  w357961.w560388.w846893.w270500.w236240 :: theorem w236240 (v : v973332 dep) (k : ℕ) : (X v ^ k : v129527 K dep) ∈ w548977 p dep K ω (k * (ω v.1.1 * w269440 p v))
L65 theorem  w357961.w560388.w846893.w270500.w123060 :: theorem w123060 (hQ : Q ∈ w548977 p dep K ω γ) : Q ∈ w271546 p dep K ω γ
L68 theorem  w357961.w560388.w846893.w270500.w215250 :: theorem w215250 (hQ : Q ∈ w548977 p dep K ω γ) : Q ∈ w360719 p dep K ω γ
L71 theorem  w357961.w560388.w846893.w270500.w778541 :: theorem w778541 (hQ : Q ∈ w360719 p dep K ω γ) (hγ : γ' < γ) : Q ∈ w518310 p dep K ω γ'
L74 theorem  w357961.w560388.w846893.w270500.w521463 :: theorem w521463 (hQ : Q ∈ w271546 p dep K ω γ) (hγ : γ < γ') : Q ∈ w240864 p dep K ω γ'
L77 theorem  w357961.w560388.w846893.w270500.w451970 :: theorem w451970 (hω : ∀ l, 0 ≤ ω l) (hQ : Q ∈ w518310 p dep K ω γ) (R : v129527 K dep) : Q * R ∈ w518310 p dep K ω γ
L80 theorem  w357961.w560388.w846893.w270500.w309182 :: theorem w309182 {v : v973332 dep} {k : ℕ} (hQ : X v ^ k * Q ∈ w240864 p dep K ω γ) : Q ∈ w240864 p dep K ω (γ - k * (ω v.1.1 * w269440 p v))
L90 theorem  w357961.w560388.w846893.w270500.w524617 :: theorem w524617 {σ : Type} {A : MvPolynomial σ K} {v : σ} {k : ℕ} (hA : ∀ a ∈ A.support, k ≤ a v) : X v ^ k ∣ A
L96 theorem  w357961.w560388.w846893.w270500.w014659 :: theorem w014659 [DecidableEq ι] (T : Finset ι) (l : ι) : 0 ≤ w502878 T l
L99 theorem  w357961.w560388.w846893.w270500.w263582 :: theorem w263582 [Fintype ι] [DecidableEq ι] : w502878 (Finset.univ : Finset ι) = 1
L105 theorem  w357961.w560388.w846893.w270500.w994173 :: theorem w994173 : Monotone (w100584 p dep K n T).F
L108 theorem  w357961.w560388.w846893.w270500.w475253 :: theorem w475253 (c : K) : algebraMap K (v129527 K dep) c ∈ (w100584 p dep K n T).F 0
L110 theorem  w357961.w560388.w846893.w270500.w543727 :: theorem w543727 (y : w300491 p ι K) : Monotone (w039200 dep K n T y).F
L113 theorem  w357961.w560388.w846893.w270500.w850413 :: theorem w850413 (y : w300491 p ι K) (c : K) : algebraMap K (v129527 K dep) c ∈ (w039200 dep K n T y).F 0
L118 theorem  w357961.w560388.w846893.w270500.w957321 :: theorem w957321 (hn : ∀ l, dep l ≤ n) {x : ℤ} (hQ : Q ∈ (w100584 p dep K n T).F x) : Q ∈ w271546 p dep K (w502878 T) (x * p / (p : ℝ) ^ n)
L128 theorem  w357961.w560388.w846893.w270500.w715585 :: theorem w715585 (hn : ∀ l, dep l ≤ n) {y : w300491 p ι K} {s : ℕ} (hQ : Q ∈ (w039200 dep K n T y).F (-s)) : v159054 dep K y Q ∈ w360719 p dep K (w502878 T) (s * p / (p : ℝ) ^ n)
L139 theorem  w357961.w560388.w846893.w270500.w846341 :: theorem w846341 (a : v174850 fun _ : κ => m + 1) : v957260 p 1 a = (∑ l, w731930 p a l : ℕ) * p / (p : ℝ) ^ (m + 1)
L144 theorem  w357961.w560388.w846893.w270500.w435199 :: theorem w435199 (hn : ∀ l, dep l ≤ m + 1) {c : ℕ} {z : w300491 p κ (v129527 K dep)} (hz : ∀ l, w548559.w265716 (w100584 p dep K (m + 1) Finset.univ) c m (z l)) {A : v129527 K fun _ : κ => m + 1} (hA :
L164 theorem  w357961.w560388.w846893.w270500.w368468 :: theorem w368468 (hn : ∀ l, dep l ≤ m + 1) {y : w300491 p ι K} {η : w300491 p κ (v129527 K dep)} (hη : ∀ l, w548559.w265716 (w039200 dep K (m + 1) T y) (-1) m (η l)) (I : v174850 fun _ : κ => m + 1) : 

===== P.M58801 (14) =====
L15 def      w357961.w560388.w846893.w401531 :: def w401531 : v129527 K w103486 →ₐ[K] v129527 K dep
L18 def      w357961.w560388.w846893.w199037 :: def w199037 : MvPolynomial ι K →ₐ[K] v129527 K dep
L20 theorem  w357961.w560388.w846893.w911167 :: theorem w911167 {c : ℝ} {Q R : v129527 K dep} (h : R ∈ w652669 p c Q) (I : v174850 dep) : D p K I R ∈ w652669 p (c + v957260 p 1 I) Q
L23 theorem  w357961.w560388.w846893.w067411 :: theorem w067411 {c c' : ℝ} {Q R : v129527 K dep} (h : R ∈ w652669 p c Q) : w652669 p c' R ≤ w652669 p (c + c') Q
L29 theorem  w357961.w560388.w846893.w979181 :: private theorem w979181 [CharP K p] (h : ∀ l, w103486 l ≤ dep l) (v : v973332 w103486) : w401531 p dep w103486 K (X v) = X (w846084.v926054 h v) ^ p ^ (dep v.1.1 - w103486 v.1.1)
L35 theorem  w357961.w560388.w846893.w810456 :: private theorem w810456 (h0 : ∀ l, 1 ≤ dep l) (l : ι) : w199037 p dep K (X l) = X (w846084.v906890 h0 l) ^ p ^ (dep l - 1)
L40 theorem  w357961.w560388.w846893.w930522 :: theorem w930522 [CharP K p] (h : ∀ l, w103486 l ≤ dep l) {c : ℝ} {Q R : v129527 K w103486} (hR : R ∈ w652669 p c Q) : w401531 p dep w103486 K R ∈ w652669 p c (w401531 p dep w103486 K Q)
L44 theorem  w357961.w560388.w846893.w856641 :: theorem w856641 [CharP K p] (h : ∀ l, w103486 l ≤ dep l) (h0 : ∀ l, 1 ≤ w103486 l) (f : MvPolynomial ι K) : w401531 p dep w103486 K (w199037 p w103486 K f) = w199037 p dep K f
L56 theorem  w357961.w560388.w846893.w952297 :: theorem w952297 (h0 : ∀ l, 1 ≤ dep l) {f : MvPolynomial ι K} {δ : ℕ} (hf : f.IsHomogeneous δ) : w199037 p dep K f ∈ w548977 p dep K 1 δ
L63 theorem  w357961.w560388.w846893.w631856 :: theorem w631856 [CharP K p] [Infinite K] {y : v973332 dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0) {Q : v129527 K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ w548977 p dep K 1 γ) (hs : Q ∈ supported K 
L93 theorem  w357961.w560388.w846893.w708363 :: private theorem w708363 (h1 : ∀ l, dep l = 1) {Q : v129527 K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ w548977 p dep K 1 γ) : ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧ w199
L111 theorem  w357961.w560388.w846893.w985290 :: private theorem w985290 [CharP K p] [Infinite K] {l : ι} (hl : 2 ≤ dep l) {Q : v129527 K dep} {γ : ℝ} {N₁ : ℕ} (hQ : Q ≠ 0) (hγ : Q ∈ w548977 p dep K 1 γ) (hN : γ ≤ N₁) (hp : N₁ < p) : ∃ (Q' : v129527
L127 theorem  w357961.w560388.w846893.w245915 :: theorem w245915 (S N₁ : ℕ) : ∃ κ : ℕ, ∀ (p : ℕ) [Fact p.Prime], κ < p → ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (Q : v129527 K dep) (γ : ℝ)
L156 theorem  w357961.w560388.w846893.w202732 :: theorem w202732 {c γ δ : ℝ} {Q R : v129527 K dep} (hQ : Q ∈ w548977 p dep K 1 γ) (hR : R ∈ w548977 p dep K 1 δ) (h : R ∈ w652669 p c Q) : R ∈ Submodule.span K {x | ∃ I : v174850 dep, v957260 p 1 I ≤ c


---

## Assistant

_Thinking:_



The w560388 cluster is a p-adic Witt-vector polynomial engine reusing Q's `Witt` toolkit (`varWitt`, `memI`, `wtDegGE`, `Filtration` all surface here). Checking its key type definitions before naming.



**Tool: shell**

**Input:**
```json
{
  "command": "python3 - << 'PY'\nimport sqlite3\ncon=sqlite3.connect('index/repo.sqlite'); con.row_factory=sqlite3.Row\nfor leaf in ['w300491','v129527','w073250','w664217','w652669','w722469','w461399','w502878','w889322','w846893','w560388','w269440','v957260','w271546','w548977']:\n    rows=con.execute(\"SELECT full_name,kind,defined_in_module,line_no,signature FROM declarations WHERE base_name=? AND kind IN ('def','abbrev','structure','class','inductive') ORDER BY defined_in_module LIMIT 3\", (leaf,)).fetchall()\n    print(f\"-- {leaf}\")\n    for x in rows: print(\"   \", x['full_name'], x['kind'], x['defined_in_module'], x['line_no'], \"::\", x['signature'][:240])\nPY"
}
```

-- w300491
    w675311.E.w300491 def P.M01368 25 :: def w300491 (G : J → v288669 N L) (x : Fin N → L) : Prop
    w810138.w300491 abbrev P.M04243 8 :: abbrev w300491 (g : ℕ)
    w439130.w893729.w303889.w300491 def P.M05499 19 :: def w300491 (N w : ℕ) (φ : K) : Prop
-- v129527
    w675311.w325207.v129527 def P.M01588 87 :: def v129527 (r : ℕ) : Ideal (MvPowerSeries σ k) where carrier
    w357961.v810778.v900361.v129527 def P.M08877 38 :: def v129527 (M S : ℕ) (ν : (R → F) → N) : Prop
    w357961.v810778.v900361.v129527 def P.M08877 38 :: def v129527 (M S : ℕ) (ν : (R → F) → N) : Prop
-- w073250
    w883580.Field.v640539.w073250 def P.M10891 63 :: def w073250 (t : Matrix κ' κ O) (S : B.T.Sub κ') : B.T.Sub κ
    w357961.w560388.w846893.w073250 def P.M36453 70 :: def w073250 : v129527 K dep →ₐ[K] v129527 (v129527 K dep) dep
    w357961.w560388.w846893.w073250 def P.M36453 73 :: def w073250 : v129527 K dep →ₐ[K] v129527 (v129527 K dep) dep
-- w664217
    w357961.w560388.w846893.w664217 def P.M36453 86 :: def w664217 (y : ι → ℤ) : w300491 p ι K
    w357961.w560388.w846893.w664217 def P.M36453 89 :: def w664217 (y : ι → ℤ) : w300491 p ι K
-- w652669
    w357961.w560388.w846893.w652669 def P.M28689 14 :: def w652669 (c : ℝ) (Q : v129527 K dep) : Ideal (v129527 K dep)
    w357961.w560388.w846893.w652669 def P.M28689 15 :: def w652669 (c : ℝ) (Q : v129527 K dep) : Ideal (v129527 K dep)
-- w722469
    w581521.w556393.w474055.w722469 def P.M06539 44 :: def w722469 (I : w958087 a J φ k) (S : w508236 D.n) (E₀ : w387038 e) : Set (J.S →+* e.W)
    w399838.M.w722469 def P.M30844 42 :: def w722469 (P : ∀ (D : w063846) (_ : w508236 D.n) (T : w534253), w057085 T D → T.w558391 → T.X → ℕ → Prop) : Prop
    w357961.w560388.w846893.w722469 abbrev P.M36453 46 :: abbrev w722469 (T : ℝ) : Submodule K (v129527 K dep)
-- w461399
    w357961.w560388.w846893.w461399 abbrev P.M36453 48 :: abbrev w461399 (T : ℝ) : Type
    w357961.w560388.w846893.w461399 abbrev P.M36453 51 :: abbrev w461399 (T : ℝ) : Type
-- w502878
    w357961.w560388.w846893.w502878 def P.M36453 92 :: def w502878 [DecidableEq ι] (T : Finset ι) : ι → ℝ
    w357961.w560388.w846893.w502878 def P.M36453 95 :: def w502878 [DecidableEq ι] (T : Finset ι) : ι → ℝ
-- w889322
    w439130.w559789.Field.w384804.w889322 abbrev P.M01668 46 :: abbrev w889322 (n r : ℕ)
    w456828.B.w889322 def P.M05671 28 :: def w889322 {L τ κ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L) : Prop
    w581521.w569026.w889322 def P.M07053 30 :: def w889322 (β : ℝ) (F : w417289 D) : Prop
-- w846893
-- w560388
-- w269440
    w228282.w990568.w269440 def P.M01006 10 :: def w269440 : MvPolynomial σ ℂ →+ ℂ
    w439130.w705092.v651840.w310941.w269440 def P.M01082 34 :: def w269440 (a : Y → v506607 n) (x : Y) : ℂ
    w439130.w893729.w657597.w269440 def P.M14088 124 :: def w269440 (S : Finset F) : v211053 Ω F
-- v957260
    w357961.w560388.w846893.v957260 def P.M36453 32 :: def v957260 (ω : ι → ℝ) (a : v174850 dep) : ℝ
    w357961.w560388.w846893.v957260 def P.M36453 36 :: def v957260 (ω : ι → ℝ) (a : v174850 dep) : ℝ
    w357961.w080701.w564828.v957260 def P.M36819 88 :: def v957260 (X : v287062 a) (η : w250134 p M) : ℝ
-- w271546
    w357961.w560388.w846893.w271546 def P.M36453 40 :: def w271546 (ω : ι → ℝ) (γ : ℝ) : Submodule K (v129527 K dep)
    w357961.w560388.w846893.w271546 def P.M36453 43 :: def w271546 (ω : ι → ℝ) (γ : ℝ) : Submodule K (v129527 K dep)
-- w548977
    w357961.w560388.w846893.w548977 def P.M36453 44 :: def w548977 (ω : ι → ℝ) (γ : ℝ) : Submodule K (v129527 K dep)
    w357961.w560388.w846893.w548977 def P.M36453 47 :: def w548977 (ω : ι → ℝ) (γ : ℝ) : Submodule K (v129527 K dep)


---

## Assistant

_Thinking:_



**Tool: read**

**Input:**
```json
{
  "path": "Arithmetic/project-01/src/P/M36453.lean",
  "limit": 120
}
```

Read file Arithmetic/project-01/src/P/M36453.lean, lines 1-106
1: module
2: public import Mathlib
3: public import Q.M97701
4: 
5: @[expose] public section
6: 
7: noncomputable section
8: namespace w357961.w560388.w846893
9: open MvPolynomial
10: 
11: def v973332 {ι : Type} (dep : ι → ℕ) : Type := {v : ι × ℕ // v.2 < dep v.1}
12: 
13: instance {ι : Type} [DecidableEq ι] (dep : ι → ℕ) : DecidableEq (v973332 dep) := Subtype.instDecidableEq
14: 
15: theorem w048810 {ι : Type} [Finite ι] (dep : ι → ℕ) : Finite (v973332 dep) :=
16:   Finite.of_injective (fun v : v973332 dep => (⟨v.1.1, ⟨v.1.2, v.2⟩⟩ : Σ l, Fin (dep l))) fun v w h => by
17:     obtain ⟨⟨l, j⟩, w573381⟩ := v
18:     obtain ⟨⟨l', j'⟩, hw⟩ := w
19:     simp only [Sigma.mk.injEq] at h
20:     obtain ⟨rfl, h⟩ := h
21:     have : j = j' := by simpa using h
22:     subst this; rfl
23: 
24: instance {ι : Type} [Finite ι] (dep : ι → ℕ) : Fintype (v973332 dep) := @Fintype.ofFinite _ (w048810 dep)
25: 
26: abbrev v129527 (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) : Type := MvPolynomial (v973332 dep) K
27: 
28: abbrev v174850 {ι : Type} (dep : ι → ℕ) : Type := v973332 dep →₀ ℕ
29: 
30: abbrev w300491 (p : ℕ) (ι : Type) (S : Type) : Type := ι → WittVector p S
31: 
32: variable (p : ℕ) {ι : Type} {dep : ι → ℕ}
33: 
34: def w269440 (v : v973332 dep) : ℝ := (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1
35: 
36: def v957260 (ω : ι → ℝ) (a : v174850 dep) : ℝ := Finsupp.weight (fun v => ω v.1.1 * w269440 p v) a
37: 
38: def w731930 [DecidableEq ι] (a : v174850 dep) (l : ι) : ℕ := Finsupp.weight (fun v : v973332 dep => if v.1.1 = l then p ^ v.1.2 else 0) a
39: 
40: section w674746
41: variable (K : Type) [CommRing K] (dep)
42: 
43: def w271546 (ω : ι → ℝ) (γ : ℝ) : Submodule K (v129527 K dep) := restrictSupport K {a | v957260 p ω a ≤ γ}
44: def w240864 (ω : ι → ℝ) (γ : ℝ) : Submodule K (v129527 K dep) := restrictSupport K {a | v957260 p ω a < γ}
45: def w360719 (ω : ι → ℝ) (γ : ℝ) : Submodule K (v129527 K dep) := restrictSupport K {a | γ ≤ v957260 p ω a}
46: def w518310 (ω : ι → ℝ) (γ : ℝ) : Submodule K (v129527 K dep) := restrictSupport K {a | γ < v957260 p ω a}
47: def w548977 (ω : ι → ℝ) (γ : ℝ) : Submodule K (v129527 K dep) := restrictSupport K {a | v957260 p ω a = γ}
48: 
49: abbrev w722469 (T : ℝ) : Submodule K (v129527 K dep) := w240864 p dep K 1 T
50: 
51: abbrev w461399 (T : ℝ) : Type := Module.Dual K (w722469 p dep K T)
52: 
53: def w181772 (T : ℝ) (N : Submodule K (v129527 K dep)) : Submodule K (w461399 p dep K T) :=
54:   (N.comap (w722469 p dep K T).subtype).dualAnnihilator
55: end w674746
56: 
57: variable [Fact p.Prime]
58: 
59: section maps
60: variable {p} (K : Type) [CommRing K]
61: 
62: def ev (dep : ι → ℕ) {S : Type} [CommRing S] [Algebra K S] (z : w300491 p ι S) : v129527 K dep →ₐ[K] S :=
63:   aeval fun v => (z v.1.1).coeff v.1.2
64: 
65: def w300491.map {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (z : w300491 p ι S) : w300491 p ι S' :=
66:   fun l => WittVector.map f (z l)
67: 
68: variable (p dep) in
69: def w317477 : w300491 p ι (v129527 K dep) := fun l =>
70:   WittVector.mk p fun j => if h : j < dep l then X (⟨(l, j), h⟩ : v973332 dep) else 0
71: 
72: variable (p dep) in
73: def w073250 : v129527 K dep →ₐ[K] v129527 (v129527 K dep) dep :=
74:   ev K dep (w300491.map (C : v129527 K dep →+* v129527 (v129527 K dep) dep) (w317477 p dep K) + w317477 p dep (v129527 K dep))
75: 
76: variable (p) in
77: def D (I : v174850 dep) : Module.End K (v129527 K dep) :=
78:   ((lcoeff (v129527 K dep) I).restrictScalars K).comp (w073250 p dep K).toLinearMap
79: 
80: variable (dep) in
81: def v159054 (y : w300491 p ι K) : v129527 K dep →ₐ[K] v129527 K dep :=
82:   ev K dep (w300491.map (C : K →+* v129527 K dep) y + w317477 p dep K)
83: 
84: variable (dep) in
85: def w084218 (y : w300491 p ι K) (ω : ι → ℝ) (θ : ℝ) : Submodule K (v129527 K dep) :=
86:   (w518310 p dep K ω θ).comap (v159054 dep K y).toLinearMap
87: 
88: variable (p) in
89: def w664217 (y : ι → ℤ) : w300491 p ι K := fun l => (y l : WittVector p K)
90: 
91: def w300491.v254319 {S : Type} [CommRing S] (i : ι → ℕ) (z : w300491 p ι S) : w300491 p ι S :=
92:   fun l => (⇑(WittVector.frobenius (p := p) (R := S)))^[i l] (z l)
93: end maps
94: 
95: def w502878 [DecidableEq ι] (T : Finset ι) : ι → ℝ := fun l => if l ∈ T then 1 else 0
96: 
97: def w949607 (n : ℕ) : Fin 7 → ℕ := fun l => if l = 6 then 1 else n
98: 
99: def w543558 {n : ℕ} (v : Fin 6 × Fin n) : v973332 (w949607 n) :=
100:   ⟨(v.1.castSucc, v.2), by
101:     have : v.1.castSucc ≠ (6 : Fin 7) := (Fin.castSucc_lt_last v.1).ne
102:     simp [w949607, this]⟩
103: 
104: def w370381 (n : ℕ) : v973332 (w949607 n) := ⟨(6, 0), by simp [w949607]⟩
105: 
106: end w357961.w560388.w846893

---

## Assistant

_Thinking:_


