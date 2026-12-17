# Method, scope, and findings that affect later phases

This note records how Phase 1 (index + anchors) and Phase 2 (Q/) were built, what the
tools do and do not guarantee, and several empirical findings that contradict or qualify
assumptions in `DEOBF_PLAN.md`. Later phases (core engine, vertical slices, renamer) should
read the contested-leaf warnings before keying anything by bare leaf id.

## Rebuild (order matters)

```bash
python3 tools/build_index.py      # index/repo.sqlite + index/*.md summaries (~28 s)
python3 tools/extract_anchors.py  # seeds maps/ from rfl anchors, refreshes anchors table
python3 tools/curate_q.py         # applies tools/q_names.py (Q names) on top of the anchor seed
```

`Arithmetic/` is never written. `index/repo.sqlite` and `index/q_signatures.txt` are
gitignored. Running `extract_anchors.py` after `curate_q.py` is safe for curated entries
(source `file`/`manual` is kept), but the three anchor/Q leaf collisions below regain their
`q_alternatives` only when `curate_q.py` is re-run, so always finish with `curate_q.py`.

## Phase 1 numbers (verified by running the tools)

- 100,481 file instances in 15 projects; 39,600 unique contents (sha256);
  39,616 distinct `(relpath, sha256)` variants; 35,529 distinct relpaths/modules.
- Layers: P 96,952 instances / 34,860 modules; Q 903 / 62; R 2,490 / 498;
  Statements 119 / 107 (module names collide across projects, see below); root 17 / 2.
- 402,484 declaration rows and 122,097 import rows across distinct variants.
- 282,309 distinct obfuscated ids referenced; 217,006 of them also occur as a declared
  base name somewhere. Most declaration leaves are proof-local lemmas used only in their
  own file, so leaf counts are large and "declared somewhere" is a weak signal.
- Canonical module graph is acyclic (topo layers 0–271). The *union* graph (edges unioned
  over variants of a module) has cycles involving 150 modules; this is an artefact of
  mixing variants across projects (notably `Statements/*`, whose module names recur in
  several projects with per-project contents).

## Graph choices (two graphs, deliberately)

- **Canonical-variant graph**: one content per module (the variant with the most file
  instances; ties broken by sha). Used for topological layers and for `index/q_modules.tsv`.
  Zero unplaced nodes.
- **Union graph**: edges unioned over all variants. Used for in-degree/hub rankings and for
  per-statement transitive counts in `index/statement_dependencies.*`. Those counts are
  therefore slight over-approximations when a statement's own modules have variants in
  other projects (e.g. project-12's closure counts 23 modules that are not files in
  project-12). Per-variant edges are preserved in the `imports` table
  (`src_relpath`, `src_sha256`) for exact per-project queries.

## Parser limits (indexing only, not a Lean substitute)

Declarations are recovered with a line-oriented regex plus a namespace/section scope
stack. Signatures are truncated at the first `:=` and capped (12 lines / 700 chars).
Consequences: the signature of a declaration whose binder defaults contain `:=` is cut
early; equation-compiler definitions (`def f | pat => ...`) get only a head signature;
structure fields are not extracted as declarations (they are documented by hand for Q in
`docs/Q-overview.md`); declarations reached only via multi-line attributes may be missed.
Counts above should be read with that tolerance (±a few hundred declarations).

## Anchors: suffix alignment is the design

`tools/extract_anchors.py` finds 431 equality occurrences in the 56 `*Proved*.lean`
files, covering 322 unique (readable-suffix, obfuscated) pairs — i.e. the plan's "120 rfl
anchor theorems" unpack to 431 component equalities, usually grouped in conjunctions.
In 430 occurrences the readable path has exactly one more component than the obfuscated
path: the leading statement-root component (e.g. `FourTermEquation.Arithmetic.PlaneOctic.HeightLe`
vs `w439130.w242815.w493557`). Suffix alignment after dropping that root is therefore
exact, and every full obfuscated path maps to a unique readable suffix except
`w439130.w330191` (`Arithmetic.cRel` vs `Arithmetic.kappa1`). The one equal-length case is
`ExtendedRiemannHypothesis.Statement = w920300.w740790`, where the root itself aligns.
76 proper namespace-prefix paths and 302 anchored leaves are seeded at confidence `exact`;
`maps/namespaces.json` (path-keyed) is authoritative over `maps/symbols.json` (leaf-keyed)
where they disagree.

## Finding: leaf ids are not globally unique names

The plan's premise that an id "unlocked everywhere" holds for most anchored leaves, but
there are systematic exceptions that any renamer must handle by full path/position:

- **Anchor-contested leaf**: `w330191` is `cRel` in one project and `kappa1` in another
  (both directly under `w439130`). This is also the single full-path conflict.
- **Role-contested ids**: `v992012` is the leaf `Bounded` but the namespace component
  `BoundedDegree`; `v819083` is the leaf `Points` but the namespace component `PointBounds`.
  A componentwise leaf dictionary would rename these wrongly; path-keyed mappings are exact.
- **10 Q-internal contested leaves** (same leaf, different proposed names in different Q
  namespaces): `v036057, v121055, v233583, v376620, v609327, w220534, w317477, w431753,
  w488775, w499190` — listed with contexts in `index/q_curation.md`.
- **3 Q-vs-anchor collisions**, kept anchor-exact with Q alternatives recorded in
  `maps/symbols.json`: `v089970` (anchor `arithmeticAction` vs Q `matAct`),
  `v439092` (anchor `cone` vs Q `tangentSpace`), `v655071` (anchor `count` vs Q
  `exists_wtSeries_bound`).
- Conversely, most leaves *are* reused with the same meaning across namespaces
  (pattern lemmas such as `v078602` = finite-sum closure, `v227210` = product closure,
  `w881442` = triangle, `w236842` = bound), which is what makes the Q naming in
  `tools/q_names.py` mostly leaf-based with explicit full-name overrides.

`maps/symbols.json` therefore uses leaf keys with `namespaces` lists and `alternatives`
for contested leaves, deviating from the plan's single-`namespace` sketch where the data
requires it. Entries keep the plan's fields (`name/kind/namespace/defined_in/confidence/
source/notes`) plus extras (`kinds`, `namespaces`, `defined_in_modules`, `alternatives`).

## Finding: Q has two content variants

For 56 of the 62 Q modules there are two distinct texts under the same relpath: a majority
text used by project-01…project-13, and an alternate proof text shared by
project-zilber-pink and, for the 35 files it contains, project-zeros. The alternate text has identical declarations for
most files but adds 23 private helper declarations (listed at the end of
`tools/q_names.py`). `tools/curate_q.py` names declarations from **all** variants
(1,298 declaration rows; 1,142 obfuscated-leaf, 563 distinct leaves; 0 missing, 0
full-name collisions after curation). The alternate variant of Q/M59716 additionally
appears in a third text (three variants total for that one module).

## Interface from P into Q (for Phase 3)

Only 108 distinct P modules import Q directly (variant-level count), yet every
statement's transitive closure reaches all 62 Q modules (35 in project-zeros): the core
P hubs re-export the Q interface transitively. The most directly imported Q modules are
M31110 (50 P importers; memI/coeffScale Witt lemmas), M54411 (19), M32042 (13),
M18194 (12) and M15210 (10). Phase 3 should therefore expect Q names to surface mostly
through `w357961`/`w439130` P files rather than direct imports.

## What Phase 1 does not do

No Lean build (per plan, `lean`/`lake` are unavailable here), no renaming (Phase 5), and
no semantic proof checking of the anchor equalities beyond the recorded `rfl` occurrences
in the source. Declaration signatures in the index are regex-derived (see limits above);
exact statements for Phase 3/4 work should be read in the source files.

## Phase 3: core engine (`w357961` + `w387988`)

Rebuild order extends the Phase 1-2 chain:

```bash
python3 tools/build_index.py
python3 tools/extract_anchors.py
python3 tools/curate_q.py
python3 tools/dump_core.py      # index/core_* structural dump (read-only)
python3 tools/curate_core.py    # applies tools/core_names.py on top of anchors + Q
```

`tools/dump_core.py` defines the structural vocabulary (defining module per root,
primary depth<=3 cluster, hub in-degree, export boundary by primary consumer
cluster). `tools/curate_core.py` mirrors `curate_q.py` with three protections: it
never overwrites anchor-exact or Q-curated entries (their core alternatives are
recorded in `core_alternatives`), it tags its own entries `source: core` and prunes
and rewrites them on each run, so `maps/*.json` is a pure function of
`tools/core_names.py` plus the anchor/Q entries. The locked scope is 45 modules
(`SCOPE_MODULES` in `tools/core_names.py`): top-10 hubs per root, top-5 export-boundary
modules per (consumer, core root) pair, and the class-defining/foundation modules
read bottom-up. That is 1,863 declaration rows across all content variants (1,158
canonical at scope lock; alternate-variant helpers are included). Final checks: 0
missing names, 0 full-name collisions, 0 namespace gaps, 0 namespace readable-path
collisions, module coverage exactly the locked scope.

Findings that matter for later phases:

- **Leaf ids are not names.** The same leaf means different things in different
  roots or even clusters: `w560912` is Q's `Filtration` class but in `w357961` it is
  also a whole `LatticeVar` namespace; `w731930` is Q's `shiftWitt` in one place and a
  component-weight function in the `w560388` cluster; `w296260` is Q's `wtSeries` but
  `totalVal` in the lattice-valuation cluster. A renamer must resolve by full path,
  never by bare leaf (this repeats the Phase 2 conclusion at larger scale).
- **`w357961.w534253` is a shim, not a theory**: it wraps copies of `w357961` namespaces
  for project-zilber-pink (1 project). It inflates variant counts (1,368 variants) and
  must not be read as an independent mathematical cluster.
- **Anchor-exact names exist for `w387988`**: the `rfl` anchors give `Corollaries`
  (root), `ConductorCount`, `LogCotangent`, `GeneratedCotangent`, `Curves`,
  `SumProduct`, `SumProduct.ExplicitConstantsForm`. All other core names are
  proposals with per-symbol confidence in `maps/symbols.json`.
- **The `Arithmetic` interface is concentrated**: `w439130` imports `P.M28137` from
  45 primary modules (the weighted Witt-polynomial membership API), and `w920300`
  imports `P.M74183` from 146 (the probability/independence API); project-zeros
  imports no `w387988` module directly. Details in `docs/core-engine.md`.

## Phase 4: project-12 vertical slice (`FourTermEquation`)

```bash
python3 tools/trace_spine.py   # index/p12_spine.{tsv,md}
python3 tools/curate_p12.py    # applies tools/p12_names.py on top of anchors+Q+core
```

`tools/trace_spine.py` uses the exact per-project graph (imports joined with
files on (relpath, sha256) for project-12), not the union graph, and reports
depth, in-degree within the closure, primary depth<=3 cluster, defined roots
and boundary imports per reachable module. From
`Statements/FourTermEquationProvedA.lean`, 3,393 modules are reachable, but
the Corollaries/Core/Q boundary is hit at depth 4/6/6; depths 6-24 are shared
library.

`tools/curate_p12.py` is the Phase 4 analogue of `curate_core.py` with one
extension: the readable full name of a declaration is resolved by longest
curated namespace prefix over the *full name* (not just the enclosing
namespace), because some declarations re-root with `_root_` (e.g.
`w357961.w080701._root_.w439130.v113175.*`). Scope: 9 spine modules, 121
declaration rows across all variants; final checks 0 missing, 0 collisions,
0 namespace gaps, module coverage exactly the locked scope.

Findings:

- The full chain is short: the Proved file anchors the public statement to
  `w439130.w242815.w356692` (`OffLines`, anchor-exact) and proves
  `w646867 : w356692 := w502001 v211985` (`P/M20912.lean:35`), where
  `w502001` (`P/M08018.lean:232`) is the four-term-to-three-term reduction and
  `v211985` (`P/M71664.lean:9`) is `w973136` (`P/M02276.lean:294`), the
  general-position height bound proved from the `w387988` geometry.
- **Leaf reuse across the two roots is real**: `v211985` is a `v810778` proof
  in `M71664` but a `False`-producing contradiction argument in `M22157`;
  `v817492` is both a namespace (`w439130.v817492`) in `M02276`/`M07758` and
  a definition (`w439130.v113175.v817492`) in `M25981`. Full-path keys are
  mandatory.
- The `N = 8` exclusion in `OffLines` corresponds to the extra exceptional
  component families classified by `w691468`/`w624524` (`P/M20795.lean:87,90`).
- Uninterpreted branches are listed in `docs/project-12-FourTermEquation.md`
  (the `w387988` geometry, the 3,334 modules below the boundary, the p-adic
  model targets).

## Phase 6A: project-zeros (`w920300`)

`tools/trace_spine.py` is now generic (`--project/--start/--main-module/
--out-prefix`); `tools/zeros_names.py` + `tools/curate_zeros.py` are the
Phase 6A curation pair (same merge protections as Phase 5, entries tagged
`source: zeros`, `index/zeros_curation.md`). Scope: 16 modules, 88
declaration rows across all variants; 0 missing, 0 collisions, 0 namespace
gaps. Rebuild order: `... -> curate_p12.py -> curate_zeros.py`.

Findings:

- `w920300` is anchor-exact `ExtendedRiemannHypothesis` and is the whole
  project-zeros umbrella, not just the ERH statement. The three statements
  reduce to the same field package: ERH -> `P.M80051`, Artin ->
  `P.M13623`, Dedekind -> `P.M72031 -> P.M13623`; all reach
  `P.M26845 -> P.M44547 -> P.M27266` (Core) and the Walsh chain to
  `Q.M15507` (`Q.Kernel.WalshFourier`).
- The six analytic inputs (GRH for Dirichlet L-functions, ERH, Dedekind
  functional equation, Hecke L-functions, convexity, Artin-Hecke
  reciprocity) are stated once in `P/M33870.lean` under the root namespace
  `v648205`, which reuses the leaf of `w439130.v648205`
  (`Arithmetic.Deduction`) - full-path keys again.
- `w920300.w296662.w565755` is NOT in the ERH closure; it is reached only
  from the Artin/Dedekind spines at depth 16/17. Its modules are the deepest
  direct consumers of `Core.WittPoly`, `Core.Random` and `Core.ConeMetric`.
- Details and the read/unread boundary: `docs/project-zeros.md`.


## Phase 5: deterministic renamer (`tools/apply_map.py`)

`tools/apply_map.py --project <p>` materializes `deobf/<p>/` from
`Arithmetic/<p>/` (read-only) plus `maps/*.json`; `--file <relpath>` previews
one file. `deobf/` is gitignored and regenerated.

Resolution rules (all path-aware; see the tool docstring):

- Token-aware lexing: comments (line and nested block), strings, raw strings,
  char literals and `«quoted»` identifiers are skipped; only identifier
  tokens in code are rewritten. No substring replacement.
- A dotted path is walked component by component. At each step the
  accumulated obfuscated prefix is looked up first as a namespace
  (`maps/namespaces.json`) and then as a declaration (`maps/symbols.json`,
  including the `q_/core_/p12_alternatives` full-path dictionaries; the
  declaration must also exist in the index). A token is rewritten only when
  its last component resolves, so partially understood paths are left alone.
- Lean's resolution order is reproduced: the enclosing namespace and its
  proper ancestors, then each active `open` namespace (scoped by
  section/namespace), then the root; `_root_.` forces the root.
- Structure fields and projections are never renamed: fields are not
  declarations in the index, and dot-notation `x.field` is skipped.
- Bare leaves are renamed consistently per file only when exactly one
  candidate resolves to one readable name, the leaf never occurs in a
  binder position, and the readable name does not already occur in the file
  (capture guard); otherwise they are left unchanged and logged.
- `import [PQR].Mxxxxx` (and public/private import) is rewritten through
  `maps/modules.json`, and the file is written at the readable module path.
  `lakefile.toml` globs are extended for the new roots; `lean-toolchain` and
  `lake-manifest.json` are copied.

Outputs: `deobf/<p>/src/` (readable tree), `lakefile.toml`, `lean-toolchain`,
`lake-manifest.json`, `reverse_map.json` (every renamed module/namespace/
symbol back to its obfuscated original) and `stats.json` (files, renamed
declarations/references/imports per class, ambiguous skips, scope
collisions). A scope-collision audit resolves every indexed declaration and
fails if two distinct obfuscated declarations get the same readable full
name.

Limitations: there is no elaborator, so macro-generated names, notation and
dot-notation field accesses are handled conservatively (skipped, never
guessed); "ambiguous skipped" in `stats.json` includes unresolved local
names. Determinism is verified by re-running (byte-identical output);
whether the materialized project compiles is not checked here (no Lean
toolchain in this environment). On project-12: 3,283 files, 0 scope
collisions, 376 imports rewritten, 1,436 declarations, 28,305 bare
references, 2,175 qualified references and 1,559 namespace headers renamed.



