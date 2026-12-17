# project-zeros (`w920300`) - ERH, Artin Holomorphy, Dedekind Conjecture

Phase 6A of `DEOBF_PLAN.md`. This is the second vertical slice, and the largest
project (6,525 files; 6,674 modules in the Dedekind closure). It maps the
proof spines of three statements to exact `project-zeros:path:line`
declarations, with confidence levels and an explicit boundary between what was
read and what was not.

Spine sources: `index/pz_{ERH,Artin,DedC,DedE}_spine.{tsv,md}` from
`tools/trace_spine.py` (exact per-project edges from `imports` joined with
`files`). Curated scope: 29 modules, 202 declaration rows, in
`tools/zeros_names.py` / `index/zeros_curation.md`.

The mechanism below the skeleton - the explicit-formula, field-package and
tensor-rank arguments, from Q/ to the final deduction - is unpacked in
**[docs/erh-proof-mechanism.md](erh-proof-mechanism.md)**.

The root namespace `w920300` is **anchor-exact** `ExtendedRiemannHypothesis`
(from `ExtendedRiemannHypothesis.Statement = w920300.w740790` in the Phase-1
`rfl` anchors); it is the project-zeros umbrella, not only the ERH statement.

## The three statements

### Extended Riemann Hypothesis

`Statements/ExtendedRiemannHypothesis.lean:8` (`Statement`): for every number
field `F` there is an entire `Z : ℂ → ℂ` with
`Z s = (s-1) * dedekindZeta F s` for `1 < re s` and `Z s = 0 → re s = 1/2`
for `0 < re s`. I.e. the zeros of the completed Dedekind zeta function in the
critical strip lie on the critical line.

`Statements/ExtendedRiemannHypothesisProvedB.lean`:
`w118672 : Statement = w920300.w740790` (rfl, line 9) and
`w765667 : Statement := w920300.w591126.w012975` (line 11).
`w920300.w740790` (`P/M62342.lean:13`) is the same statement written out in
`w920300`.

### Artin holomorphy

`Statements/ArtinHolomorphy.lean`: `ArtinLSeries` defines inertia invariants,
Frobenius elements at a prime, and Euler factors `IsEulerFactor`
(lines 25-43); `Statement` (line 57) is `ArtinConjecture`: for every
irreducible nontrivial finite-dimensional complex representation `ρ` of
`Gal(L/K)`, every prime has an Euler factor, and the Artin L-series is
holomorphic in `Re s > 1`.
`Statements/ArtinHolomorphyProved.lean:5`: `w897157 : Statement := w920300.v556251.w562178`.

### Dedekind conjecture

`Statements/DedekindConjecture.lean`:
`Quotient` (line 10): for `k ⊆ K` number fields there is an entire `g` with
`g s * ζ_k(s) = ζ_K(s)` for `Re s > 1` (so `ζ_K/ζ_k` is entire);
`Compositum` (line 17): the analogous formula for `ζ_{K⊔M} ζ_{K⊓M}`;
`Statement` (line 24) is `Quotient ∧ Compositum`.
`Statements/DedekindConjectureProvedC/E.lean` prove it via `P.M72031`.

## The spines at a glance

| statement | Proved file | main module | reachable modules | first Core | first Q |
|---|---|---|---|---|---|
| ERH | `ExtendedRiemannHypothesisProvedB` | `P.M80051` | 3,896 | depth 3 (`P.M27266`) | depth 7 (`Q.M15507`) |
| Artin | `ArtinHolomorphyProved` | `P.M13623` | 6,659 | depth 3 (`P.M27266`) | depth 7 (`Q.M15507`) |
| Dedekind C | `DedekindConjectureProvedC` | `P.M72031` | 6,674 | depth 4 (`P.M27266`) | depth 8 (`Q.M15507`) |
| Dedekind E | `DedekindConjectureProvedE` | `P.M72031` | 6,674 | depth 4 (`P.M27266`) | depth 8 (`Q.M15507`) |

All three share the same descent to Core and Q:
`... -> P.M26845 -> P.M44547 -> P.M27266` (Core) and
`P.M44547 -> P.M91195 -> P.M37296 -> P.M12252 -> P.M84849 -> Q.M15507`
(Q: `Q.Kernel.WalshFourier`). Dedekind goes through Artin (`P.M72031` imports
`P.M13623`), Artin and ERH meet in `P.M26845`.

## ERH proof chain

Top level (`P/M80051.lean`, namespace `ExtendedRiemannHypothesis.ERH`):

| line | declaration | type | proof |
|---|---|---|---|
| 11 | `w012975` (`ERH_proof`) | `w740790` (ERH) | `w551064 w797686 w578280` |
| 14 | `w457502` (`ArtinHeckeFactorization_proof`) | `w986402` | `w347739 w246187 w931557 w797686 w302545 w578280` |
| 18 | `w975308` (`exists_localFactor`) | `∀ v, ∃ P, w969198 ρ v P` | `w499763 ρ v` |

The two analytical theorems live in `P/M05175.lean`:
`w551064 : w740790` (line 72) and `w347739 : w986402` (line 35); the local
Euler factors in `P/M30947.lean:16` (`w499763`); an auxiliary Galois input in
`P/M58902.lean:21` (`w246187 : w550716`).

The two inputs of the ERH theorem are:

1. `w883580.w578280` (`mainInput`, `P/M73338.lean` bridge / `P/M26845.lean`):
   `w883580.w697485`, proved as `w442776 w257672`.
   `w257672 : w568843` (`P/M26845.lean:17`) packages the field data
   `⟨w579531, degree, w727006, w012600, baseChange⟩` where the last four come
   from `w505422 : w771794` (`P/M44547.lean:34`).
2. `v648205.v879065.w797686` (`dedekindFunctionalEquation_proof`,
   `P/M73338.lean:36`) together with the other bridged inputs
   `w931557 : w632576` (Hecke L-functions, line 38) and
   `w302545 : w590000` (Artin-Hecke reciprocity, line 41).

### The analytic inputs (`P/M33870.lean`, namespace `v648205` = `Deduction`)

This 100-line file states the six analytic facts as Props and bundles them in
`v724991` (`AnalysisInputs`):

| line | name | statement |
|---|---|---|
| 7 | `GRH_dirichlet` | zeros of every Dirichlet L-function in `0 < re < 1` have `re = 1/2` |
| 11 | `ERH` | the Dedekind-zeta statement (same as `w920300.w740790`) |
| 16 | `signOf` | `x ↦ if 0 < x then 1 else -1` |
| 18 | `HeckeChar` | Hecke character: finite part on ideals, modulus, infinite part, multiplicativity, `‖·‖ ≤ 1`, vanishing iff not coprime |
| 34 | `isPrimitive` | trivial on ideals coprime to the modulus |
| 37 | `fourierCoeff` | `∑ᶠ_{N(I)=n} c(I)` |
| 40 | `LSeries` | the L-series of the coefficients |
| 43 | `gammaFactor` | the Gamma factor of the Hecke L-function |
| 49 | `heckeLFunctions` | `s(s-1)Λ(s)` entire with the zero/entireness and growth clauses |
| 58 | `dedekindFunctionalEquation` | `ξ(1-s) = ξ(s)` for the completed Dedekind zeta |
| 64 | `convexityBound` | `ξ` grows like `exp(C‖s‖^{3/2})` |
| 70 | `artinHeckeReciprocity` | every 1-dimensional Artin representation comes from a Hecke character with matching Frobenius values and ramification |
| 80 | `AnalysisInputs` | the structure bundling all six |

`P/M73338.lean` converts these to the `w920300` encodings
(`toZeros`/`toDeduction`, lines 14/25) and exports the proofs used by
`P/M80051.lean`.

## Artin and Dedekind

`P/M13623.lean` (namespace `ExtendedRiemannHypothesis.Artin`):

| line | declaration | type | proof |
|---|---|---|---|
| 7 | `w750324` (`artinReciprocity`) | `w165825` | `w527048.w750324 w257672 w314569` |
| 10 | `w640480` (`ArtinLFunctions_proof`) | `w934547` | `w527048.w640480 w257672 w314569` |
| 13 | `w562178` (`ArtinHolomorphy_proof`) | `w305450` | `w527048.w562178 w257672 w314569` |

`P/M72031.lean` (namespace `ExtendedRiemannHypothesis.Dedekind`) derives the
Dedekind zeta properties from the Artin ones:
`w715011 : w552363 := w778041 v556251.w750324` (line 6) and
`w353361 : w158968 := w233032 v556251.w750324` (line 9).

So the sharing is: **ERH and Artin both reduce to the same field package**
`P.M26845` (`w568843`, from `P.M44547` and the Core), while **Dedekind is
proved on top of Artin**. The ERH-specific part is the direct Dedekind-zeta
statement `w740790`; the Artin-specific part is the representation-theoretic
Euler product `w986402`/`w934547`.

## Where Core and Q enter

From the ERH closure (`index/pz_ERH_spine.tsv`, primary clusters):

| Core cluster | modules in ERH closure | min depth |
|---|---|---|
| `w357961.w080701` (`Core.Random`) | 433 | 5 |
| `w357961.v174784` (`Core.Rank`) | 278 | - |
| `w357961.v810778` (`Core.Circuit`) | 221 | - |
| `w357961.w904492` | 103 | - |
| `w357961.w560912` (`Core.LatticeVar`) | 52 | 5 |
| `w357961.w560388` (`Core.WittPoly`) | 27 | 6 |
| `w357961.w903466` (`Core.ConeMetric`) | 12 | 6 |
| `w357961.w075803` (`Core.InnerCone`) | 15 | 6 |

So the ERH proof reaches `Core.Random` directly through `P.M27266`
(namespaces `w357961.w530795`, `w357961.v359527`), and `Core.ConeMetric`,
`Core.WittPoly`, `Core.InnerCone` at depth 6 through the shared engine. The
Q interface is `Q.M15507` (`Q.Kernel.WalshFourier`), reached through the
Walsh covering argument `P.M84849 -> P.M12252 -> P.M37296 -> P.M91195`
(namespaces `w357961.v816579.*`): if the main Walsh statement `w026558`
fails, the covering bounds fail, and the Hadamard/Walsh estimates on cube
subsets (using Q's Walsh matrix `w049739`) give a contradiction.

### `w920300.w296662.w565755`

This is a large `w920300` cluster (489 canonical declarations in modules
such as `P.M01664`, `P.M01981`, ...; Witt vectors, matrices and filters).
It is **not in the ERH closure at all**; it is first reached from the Artin
and Dedekind spines at depth 16/17 (e.g. `P.M49552`, `P.M70259`, `P.M90571`).
Its modules import `Core.WittPoly`, `Core.Random` and `Core.ConeMetric`
directly (Phase 3 edges), which is what makes it the deepest Core consumer
in the project. Only its interface was read here (`P/M01664.lean` etc.),
not its 489 declarations.

## Curated scope, confidence and unexamined branches

- **Curated**: 16 modules (`SCOPE_MODULES` in `tools/zeros_names.py`), 88
  declaration rows across all content variants, 0 missing names, 0
  collisions. They are the three main modules (`P.M80051`, `P.M13623`,
  `P.M72031`), their statement interfaces (`P.M62342`, `P.M05175`,
  `P.M30947`, `P.M58902`), the Deduction bridge (`P.M33870`, `P.M73338`),
  the shared field package (`P.M26845`, `P.M44547`, `P.M27266`) and the
  Walsh chain (`P.M91195`, `P.M37296`, `P.M12252`, `P.M84849`).
- **Confidence**: only `w920300` = `ExtendedRiemannHypothesis` and the
  `w740790` = `Statement` anchor are exact. The `high` names are read from
  full statements (ERH, Hecke L-functions, functional equation, reciprocity,
  the field package); `low` names (the Walsh Props, `w550716`, the p-adic
  models) record only the statement shape.
- **Unexamined**: the inside of `w551064`/`w347739`/`w527048.*` and the
  thousands of modules below depth 5; the 489 declarations of
  `w296662.w565755`; the `w387988` geometry under `P.M26845`; and the bulk
  of the Dedekind compositum proof. The trace and the curated tables give
  the skeleton, not a full proof of every branch.
- No Lean build was run.

## Regeneration

```bash
python3 tools/build_index.py && python3 tools/extract_anchors.py \
  && python3 tools/curate_q.py && python3 tools/curate_core.py \
  && python3 tools/curate_p12.py && python3 tools/curate_zeros.py
python3 tools/trace_spine.py --project project-zeros \
  --start Statements/ExtendedRiemannHypothesisProvedB.lean \
  --main-module P.M80051 --out-prefix pz_ERH
python3 tools/apply_map.py --project project-zeros
```

Verified: `curate_zeros.py` prints `OK`, the chain reproduces `maps/*.json`
byte-identically, and `apply_map.py --project project-zeros` materializes
6,525 files with 0 scope collisions (deterministic on re-run).
