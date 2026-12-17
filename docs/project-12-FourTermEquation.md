# project-12 (`FourTermEquation`) - proof blueprint

Phase 4 of `DEOBF_PLAN.md`. This is the first end-to-end vertical slice: the
smallest self-contained project (3,283 files) proving one statement,
`FourTermEquation.Bound`. It maps every major step of that proof to exact
`project-12:path:line` declarations, with confidence levels and the
unexamined sub-branches marked as such.

Spine source: `index/p12_spine.tsv` / `index/p12_spine.md`
(`tools/trace_spine.py`, exact per-project edges), and the pinned sources
under `Arithmetic/project-12/src/`.

## The statement

In `Statements/FourTermEquation.lean` (public, readable):

- `count` (line 14): `∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : P v), Real.log (Ideal.absNorm v.asIdeal)`
  - the logarithmic norm of the primes satisfying `P`.
- `HeightLe n N c x` (line 22):
  `N * logHeight x ≤ logHeight c⁻¹ + (ack 13 28 * count (fun v => ∃ i, v.valuation F (c i) ≠ 1)
   + ack 13 ([F:ℚ] + n) * (1 + log |disc F|))`.
- `OffLines` (line 26): for every number field `F`, `N ≥ 7`, `N ≠ 8`, and
  `c x : Fin 4 → F` with all `c i ≠ 0`, `∑ i, c i * x i ^ N = 0`, and every
  pairwise partial sum `c i x i ^ N + c j x j ^ N` nonzero (`i ≠ j`), one has
  `HeightLe 29 N c x`.
- `Bound` (line 31) is `OffLines`; `Statement` (line 34) is `Bound`.

Mathematically: a non-degenerate zero of a four-term diagonal equation of
degree `N ≥ 7`, `N ≠ 8` is bounded in height by the height of the
coefficients, the ramified primes of `c`, and the discriminant of `F`, with
Ackermann-type explicit constants. `N = 8` is excluded because the 8th-power
case has extra solution families (see the classification below).

### Anchoring the statement

`Statements/FourTermEquationProvedA.lean`:

| line | theorem | meaning |
|---|---|---|
| 10 | `w394553` | `count = w439130.w559789.Field.v655071` (rfl) |
| 11 | `w071628` | `HeightLe = w439130.w242815.w493557` (rfl) |
| 12 | `w010118` | `OffLines = w439130.w242815.w356692` (rfl) |
| 14 | `w118672` | `Bound = w439130.w242815.w356692` (rfl) |
| 16 | `w765667` | `: Bound := Eq.mpr w118672 w439130.w242815.w646867` |

`w493557` (`HeightLe`) and `w356692` (`OffLines`) are anchor-exact in
`maps/`; `w646867` is the final theorem.

## The spine at a glance

Breadth-first from `Statements/FourTermEquationProvedA` over the exact
project-12 import graph: 3,393 reachable modules, but the boundary is shallow.

- depth 0: 1 module (the Proved file); depth 1: 2 (`Statements.FourTermEquation`, `P.M20912`);
  depth 2: 23 (the 22 direct imports of `P.M20912` plus `Statements.FourTermEquation`);
  depths 3-5: 34 modules.
- First boundary hits (shortest path):
  - `Corollaries` (`P.M02982`) at depth 4 via `P.M20912 → P.M71664 → P.M02276 → P.M84640 → P.M02982`;
  - `Core` (`P.M44118`) at depth 6 via `... → P.M84640 → P.M35572 → P.M06900 → P.M44118`;
  - `Q` (`Q.M31110`) at depth 6 on the same path.
- Depths 6-24 (3,334 modules) are the shared library and the bulk of the
  project; they are *not* individually examined here (see Coverage).

The logical top chain:

```
FourTermEquationProvedA.w765667          (Bound)
  = w118672 ▸ w646867                    (P/M20912.lean:35)
  = w502001 v211985                      (P/M08018.lean:232, P/M71664.lean:9)
      w502001 : v810778 → w356692         (4-term reduction, M08018)
      v211985 : v810778 := ... w973136    (P/M02276.lean:294)
```

## Step 1 - the final assembly (`P/M20912.lean`, 6 theorems)

| line | theorem | type | proved by |
|---|---|---|---|
| 26 | `w381091` (`fourTermClassification_base`) | `w446596 ∧ v405209 ∧ w603879` | `⟨w922372, w807282, w455444 w922372 w955548⟩` |
| 29 | `w428773` (`heightBoundOnSolutions_holds`) | `v605873` | `w071960 w982453 w394769` |
| 31 | `w094090` (`sIntegralPointsInfiniteIff_holds`) | `w944804` | `w203834 w428773 (w315120 w922372 w807282)` |
| 33 | `w781811` (`superellipticPointsFinite_holds`) | `w711115` | `w478719 w428773 (w315120 w922372 w807282)` |
| 35 | `w646867` (`offLines_holds`) | `w356692` (`OffLines`) | `w502001 v211985` |
| 37 | `w265778` (`classification_and_cardinalities_holds`) | `w691468 ∧ w624524` | `⟨w422250 ... , w931368⟩` |

Only line 35 is on the critical path to `Bound`; the other five assemble the
supporting Props of the project statement inventory (Step 4).

## Step 2 - four terms reduce to three (`P/M08018.lean`)

`w502001 : w863832` at line 232 (`w863832 := v810778 → w356692`, `P/M85440.lean:38`).
Proof:

1. `intro hD F _ _ N hN w393059 c x hc hsum w286148` and
   `by_cases h0 : ∀ i, x i ≠ 0`.
2. **All `x i` nonzero** (line 232 onward): `hH := hD F N hN w393059 c x ⟨hsum, ...⟩`
   gives `HeightLe 28`; `HeightLe 29` follows with `nlinarith` from
   `ack_mono_right` (`ack 13 ([F:ℚ]+28) ≤ ack 13 ([F:ℚ]+29)`), the
   discriminant bound `1 ≤ 1 + log|disc F|`, and `log 2 ≤ 1`.
3. **Some `x i = 0`**: `obtain ⟨i, hi⟩`; every `j ≠ i` still has
   `c j x j ^ N ≠ 0` (`ht`), and `rw [Fin.sum_univ_four] at hsum` leaves a
   three-term equation. `fin_cases i` reduces to `v918387`.

Key declarations:

| line | declaration | gloss |
|---|---|---|
| 12 | `w221717` (`logHeight_tuple_le`) | `logHeight ![1,-2,2,2] ≤ [F:ℚ]·log 2` |
| 29 | `w730496` (`ack_ineq`) | `d + ack 13 28 · d + ack 13 (d+28) ≤ ack 13 (d+29)` |
| 40 | `w038978` (`count_le_add_of_subset`) | `P ⊆ Q ∪ R`, `Q,R` finite ⇒ `count P ≤ count Q + count R` |
| 63 | `w694172` (`ramifiedSet_finite`) | `{v | v(c) ≠ 1}` finite for `c ≠ 0` |
| 74 | `w647961` (`count_ramified_two_le`) | `count (v(2) ≠ 1) ≤ [F:ℚ]·log 2` |
| 112 | `w157214` (`logHeight_le_comp`) | `logHeight x ≤ logHeight (x ∘ f)` when `f` hits every nonzero coordinate |
| 122 | `w814917` (`generalPosition_of_three_terms`) | `v774258 ![2ta,-ta,tb,te]` when `ta+tb+te = 0` and all nonzero/distinct |
| 138 | `w369367` (`logHeight_inv_tuple_le`) | `logHeight ![2ca,-ca,cb,ce]⁻¹ ≤ logHeight c⁻¹ + [F:ℚ]·log 2` |
| 150 | `v537254` (`heightLe_of_three_cover`) | three-term cover, distinct partial sums ⇒ `HeightLe 29` |
| 213 | `v918387` (`heightLe_of_three_terms`) | three nonzero terms ⇒ `HeightLe 29` |
| 232 | `w502001` (`offLines_of_generalPosition`) | `v810778 → w356692` |

`v537254` (line 150) is the technical heart: with `f = ![a,a,b,e]` and
`c' = ![2ca,-ca,cb,ce]` it applies the general-position hypothesis `hD` to
`c' * (x ∘ f)^N` (general position by `w814917`), transfers the ramification
count of `c'` to that of `c` plus the primes over 2 (`w038978`, `w694172`,
`w647961`), bounds `logHeight x ≤ logHeight (x ∘ f)` (`w157214`) and
`logHeight c'⁻¹` (`w369367`), and closes with the Ackermann arithmetic
`w730496`.

`v918387` (line 213) splits on `c p x p^N = c q x q^N` and `= c r x r^N`;
each case relabels the three indices and applies `v537254`.

## Step 3 - where `v810778` comes from (`P/M71664.lean` → `P/M02276.lean` → `w387988`)

`v211985 : v810778` (`P/M71664.lean:9`) is exactly
`w439130.v817492.w973136` (namespace `Arithmetic.CurveFamily`). The other
M71664 exports feed the supporting Props:

| line | declaration | type | source |
|---|---|---|---|
| 7 | `w982453` (`heightDichotomy_holds`) | `w487288` | `w387988...w230105` (`P/M84640.lean:72`) |
| 9 | `v211985` (`heightBoundGeneralPosition_holds`) | `v810778` | `w973136` (`P/M02276.lean:294`) |
| 11 | `low` (readable) | `w135607` | `w213923` (`P/M07758.lean:108`) |
| 13 | `w251863` (`uniformCurveBound_holds`) | `w057554.w113691` | `w974215` (`P/M07758.lean:103`) |
| 16 | `w715048` (`kaehlerFiniteDimensional_holds`) | `w189391` | direct proof |

`w973136` (`P/M02276.lean:294`): for `N ≥ 7`, `N ≠ 8`, `v774258 (c i x i^N)`,
`N·logHeight x ≤ logHeight c⁻¹ + ack 13 28·count + ack 13 ([F:ℚ]+28)(1+log|disc|)`.
It is the last step of a height-computation chain in the same module:

| line | declaration | gloss |
|---|---|---|
| 11 | `v473267` (`logHeight_add_le`) | `logHeight₁ (x+y) ≤ logHeight₁ x + logHeight₁ y + [M:ℚ]` |
| 16 | `w495199` (`logHeight_natCast_le`) | `logHeight₁ n ≤ n·[M:ℚ]` |
| 21 | `w353605` (`logHeight_ofNat_le`) | same for `Nat.AtLeastTwo` literals |
| 23 | `w072318` (`logHeight_le_of_quadratic`) | height bound from `x^2 = a x - b` |
| 29 | `w019388` (`logHeight_fin4_le`) | `logHeight t ≤ ∑ j logHeight₁ (t j)` |
| 37 | `w918537` (`logHeight_coord_le`) | coordinate height of `w582710 x y` |
| 51 | `w438168` (`logHeight_of_curvePair_le`) | mutual height bounds for a curve pair |
| 68 | `w020287` (`logHeight_of_curvePair_le_of_eighth`) | special case `x^8 = 1` or `y^8 = 1` |
| 90 | `w046142` (`count_ramification_le`) | ramification count bound `≤ 7/4 · logHeight₁ x` |
| 181 | `w443447` (`height_le_of_gcd`) | height bound under a gcd normalisation |
| 244 | `w920736` (`heightBound_of_SIntegral`) | height bound from the S-integral unit condition |
| 278 | `w785177` (`logHeight_pow_le`) | multi-exponent version |
| 294 | `w973136` (`heightBound_of_generalPosition`) | the exported theorem |

`P/M84640.lean` provides the Ackermann bookkeeping and the height dichotomy
`w230105` (line 72): either all `s i` become algebraic over `F`, or
`logHeight s ≤ ack 13 28 · w611714 s + ack 13 ([F:ℚ]+28)(1+log|disc F|)`.
`P/M07758.lean` exports a chain of p-adic model/geometry Props (lines
103-165: `w974215`, `w213923`, `w961102`, `w869396`, `w901346`, `v807956`,
`w672876`, `w601307`, `w316019`, `w534674`, `w204912`, `w171888`).

## Step 4 - the supporting Props (`P/M20795.lean`, `P/M85440.lean`)

These two files *are* the project's statement inventory: 24 definitions in
M20795 and 29 Prop definitions in M85440, all named in `maps/`.

Concrete objects (`P/M20795.lean`):

| line | name | definition |
|---|---|---|
| 10 | `quarticForm` | `m⁴ - p t (5248 m² + 81920 m (p+t) + 262144 (p²+t²) + 192512 p t)` |
| 13 | `fourTermInvariant` | `w324735 ((u₀-u₁)²-4u₂u₃) (u₀u₁) (u₂u₃)` |
| 15 | `cyclicSwap` | `Equiv.swap 1 j.succ` |
| 17 | `isDegenerate` | `∃ j, fourTermInvariant (u ∘ cyclicSwap j) = 0` |
| 20 | `ellipticCurve` | `{P : R × R | P.2² = P.1³ + P.1 + 2}` (the curve `y² = x³ + x + 2`) |
| 22 | `pointToTuple` | `P ↦ ![(P.1²+3-2P.2)², (P.1²+3+2P.2)², -2(P.1+1)⁴, -32]` |
| 53 | `HeightLe` | anchor (line 53 of source; `w439130.w242815.w493557`) |
| 57 | `OffLines` | anchor (`w356692`) |
| 63-85 | `hasTranscendentalRatio`, `projectiveVanishing`, `solutionCurves`, `isDiagonalPair`, `onQuadric`, `diagonalComponents`, `exceptionalComponents`, `solutionCurvesClassification`, `componentCardinalities` | the N-th power component classification |

The classification statement `w691468` (line 87): for algebraically closed
`k` of characteristic zero and `N ≥ 7`, the solution curves of
`∑ a i^N = 0` at `N = 8` are `diagonalComponents 8 ∪ exceptionalComponents`,
and otherwise exactly `diagonalComponents N`; `w624524` (line 90) gives the
cardinalities `3N²` and `384` and disjointness.

The key Props (`P/M85440.lean`), in proof order:

| line | name | statement |
|---|---|---|
| 7 | `heightDichotomy` | algebraic or height-bounded (4-tuple `s`) |
| 11 | `heightBoundGeneralPosition` | `v774258 (c x^N) ⇒ HeightLe 28` (Step 2's input) |
| 14 | `curveCountBound` | number of curves with `w236986 ≤ 1` is bounded |
| 17 | `kaehlerFiniteDimensional` | Kähler differentials are finite-dimensional |
| 20 | `degenerateOfAlgebraic` | if all coordinates are algebraic then degenerate |
| 22 | `algebraicOfDegenerateSumZero` | zero-sum degenerate ⇒ algebraic |
| 25 | `classificationImpliesAlgebraic` | `w446596 → w465779` |
| 27 | `exceptionalTupleFinite` | the `u₃ = -32` exceptional tuples are finite |
| 30 | `exceptionalTupleFiniteOfClassification` | `w446596 → v405209 → v633830` |
| 32 | `heightBoundOnSolutionsOf` | `w487288 → w014167 → v605873` |
| 34 | `sIntegralPointsInfiniteIffOf` | `v605873 → v633830 → w944804` |
| 36 | `superellipticFiniteOf` | `v605873 → v633830 → w711115` |
| 38 | `offLinesOfGeneralPosition` | `v810778 → w356692` (Step 2) |
| 40 | `existsRoot` | squarefree polynomial with a root in a suitable field |
| 43 | `componentIrreducibleOf` | `w446596 → v748001 → w603879` |
| 45 | `eighthPowerDegenerate` | parametrised 8th-power degeneracy over `k` |
| 48 | `eighthPowerDegenerateOfKeyIneq` | `w165290.w598138 → w014167 → w062329 ℂ` |
| 50 | `eighthPowerDegenerateAllFields` | `∀ k, w062329 k` |
| 52 | `eighthPowerDegenerateOfInputs` | `w135607 → w113691 → v748001 → w062329 ℂ → w042021` |
| 54 | `exponentTwoBound` | `τ^n = c (P₁+1)^m`, `2m < n` ⇒ `2 ≤ w236986` |
| 58 | `exponentTwoBoundOf` | `w189391 → w060531` |
| 60 | `powerSumRigidity` | `∑ a i^N = 0` and degenerate ⇒ `N = 8` and all ratios transcendental |
| 64 | `powerSumRigidityOf` | `w446596 → v405209 → w060531 → w258757` |
| 66 | `eighthPowerComponents` | all-algebraic 8th powers land on a diagonal/exceptional component |
| 70 | `diagonalCurveIdeal` | the diagonal component's ideal is `{x | isDiagonalPair ζ η x}` |
| 73 | `exceptionalCurveIdeal` | the exceptional component's ideal is `{x | onQuadric δ β γ x}` |
| 77 | `exceptionalCurveExists` | existence of a field/point realising each exceptional component |
| 81 | `exceptionalCurveExistsOf` | `w113691 → v748001 → w863305` |
| 83 | `classificationAssembly` | `w042021 → w258757 → w465779 → v645707 → w268449 → w979801 → w863305 → w691468` |

The two `M20912` lines 29-33 and 37 are the assembly of these Props
(`heightBoundOnSolutions`, `sIntegralPointsInfiniteIff`, `superellipticPointsFinite`,
`classification_and_cardinalities`), and `w381091` (line 26) supplies the
base classification `w446596 ∧ v405209 ∧ w603879` from the modules
`P.M90956` (`w446596`), `P.M20795`-adjacent model theory (`v405209`), and
`P.M030404` (`w603879`).

## Coverage, confidence, unexamined branches

- **Curated scope**: 9 modules, 121 declaration rows, all content variants
  (`tools/p12_names.py`, `SCOPE_MODULES`). `curate_p12.py`: 0 missing,
  0 collisions, 0 namespace gaps.
- **Confidence**: names are proposals (`source: p12`). Only `w493557`
  (`HeightLe`), `w356692` (`OffLines`), `v359527` (`Full`), `v405209`
  (`Birational`), `v439092` (`cone`) are anchor-exact in `maps/` (the last
  three differ from the p12 proposals, which were kept as alternatives).
  `high` names in the tables above are those whose statements were read in
  full; `low` names (the p-adic model statements, the approximation
  conditions) record only the statement shape.
- **Unexamined sub-branches** (explicitly out of scope here):
  - the geometric input below `w387988` (curves/height/Kähler machinery)
    and the `w357961` Core modules it uses (`P.M44118`, `Q.M31110` at depth 6);
  - the 3,334 modules at depths 6-24 of the spine (the shared library and
    the rest of project-12's 3,283 files);
  - `P.M85346`, `P.M68678`, `P.M60413`, ... (the p-adic model target Props
    behind `P.M07758`), which were only consulted for one-line glosses;
  - the `N = 8` exceptional families beyond their statements
    (`w018971`, `v094498`, `w691468`).
- No Lean build was run; the blueprint follows statements and proof terms
  in the pinned sources, not elaboration.

## Regeneration

```bash
python3 tools/build_index.py && python3 tools/extract_anchors.py \
  && python3 tools/curate_q.py && python3 tools/curate_core.py \
  && python3 tools/curate_p12.py
```

Verified: `curate_p12.py` prints `OK`, and the chain reproduces
`maps/*.json` byte-identically. Structural spine: `python3 tools/trace_spine.py`.
