# The ERH proof mechanism (Phase 6A-Deep)

Companion to `docs/project-zeros.md`. It unpacks the actual argument behind
`ExtendedRiemannHypothesis.Statement`, from `Q/` and the Core up to
`Statements/ExtendedRiemannHypothesis.lean`, with exact
`project-zeros:path:line` citations. All citations are against the pinned
sources in `Arithmetic/project-zeros/src/` (representative project of each
variant). Confidence is marked where the reading is partial.

## The endpoint

`Statements/ExtendedRiemannHypothesis.lean:8` (`Statement`): for every
number field `F` there is an entire `Z` with `Z s = (s-1) ζ_F(s)` for
`1 < re s` and `Z s = 0 → re s = 1/2` for `0 < re s`.
`ExtendedRiemannHypothesisProvedB.lean:9-11` anchors it to `w920300.w740790`
and proves it by `w920300.w591126.w012975`.

## The two inputs of the final deduction

`P/M33739.lean:66` (`w920300.w930170.w012975`, now `ERH_of_inputs`):

```
theorem w012975 (w512847 : w230043) (w051453 : w883580.w697485) : w740790
```

- `w512847 : w230043` = the **functional equation** of the completed
  Dedekind zeta (`P/M33870.lean:58`, `dedekindFunctionalEquation`):
  `∃ ξ, Differentiable ξ ∧ ξ(1-s) = ξ(s) ∧ ξ(s) = s(s-1)|disc|^(s/2)·Γℝ(s)^r₁·Γℂ(s)^r₂·ζ_K(s)`
  for `re s > 1`.
- `w051453 : w883580.w697485` = **nonvanishing on Re > 1/2**
  (`P/M87040.lean:16`): `∀ K, ∃ Z, DifferentiableOn Z {σ₀ < re} ∧ (Z = (s-1)ζ for re > 1) ∧ Z ≠ 0 on {1/2 < re}`
  (`w937773` at line 11).

The argument (`P/M33739.lean:66-110`, namespace `…Zeta.Completion`):

1. Put `H s := ξ s * completionFactor s`, where `completionFactor`
   (`w470266`, line 23) is the inverse of `|disc|^(s/2)·Γℝ^r₁·Γℂ^r₂`.
   `H` is entire (`w989352`, line 27), `H 0 = 0` (`w180505`, line 37).
2. `dslope H 0 s = H s / s` for `s ≠ 0`; the divided slope is entire
   (`w675658`) and for `1 < re s` equals `(s-1) ζ_K(s)`.
3. The nonvanishing input gives an analytic `W` on `{1/2 < re}` with
   `W ≠ 0` there and `W = (s-1)ζ_K` for `re > 1`. By the identity theorem on
   the half-plane (`eqOn_of_preconnected_of_eventuallyEq`), `dslope H 0 = W`
   on `{1/2 < re}`, hence `dslope H 0 ≠ 0` there.
4. The functional equation makes `dslope H 0` symmetric (`hrefl`): if
   `0 < re s < 1/2` and `dslope H 0 s = 0`, then `dslope H 0 (1-s) = 0`
   with `re (1-s) > 1/2` - a contradiction. Combined with step 3, every
   zero in `0 < re s < 1` has `re s = 1/2`.
5. `Z := dslope H 0` is entire and satisfies the statement.

This is the classical "RH from the functional equation plus nonvanishing in
`Re > 1/2`". The mathematical content is entirely in `w697485`.

## Nonvanishing from the field package

`P/M13249.lean:34` (`w442776`, now `nonvanishingHalf_of_fieldPackage`):

```
theorem w442776 (h : w568843) : w697485 :=
  w085564 fun L _ _ _ δ w522544 hδ =>
    w979540 (w001988 L) w522544 hδ.le (w528948 L (w991270 h L) δ w522544 hδ)
```

Read bottom-up:

1. `w991270 h L : w135404 L` (`P/M66326.lean:24`): from the field package and
   any Galois number field `L`, `heightDatumExists` - for every `c₀` there is
   a `w178017` datum whose height `w809109` is `≥ c₀` (`w135404`, line 21).
2. `w528948 L (hw : w135404 L) : ∀ δ, 0 < δ → δ < 1/2 → w536640 (frobeniusWeight L) (splitPrimes L) δ`
   (`P/M13249.lean:24`): the **explicit-formula bound** `w536640`
   (`P/M29208.lean:34`) for the Frobenius-density weights `sh = w761053`
   (`P/M29208.lean:50`) and the completely split primes `𝒬 = w844987`
   (line 57). Its statement: there are `A ≥ 1` and, for each `B`, a `C`
   with, eventually in `x`, for every dyadic range `x^A ≤ q ≤ x^B`, every
   conjugacy class `c` and suitable `Z ≥ (qx)^2`, an `x' ∈ [qx(1-x^{-δ}), qx]`
   such that

   ```
   ∑_{p ≤ Z prime} sh c p · log p · (K(x/p)/x - K(x'/p)/x')
       ≤ 4/|Γ| · log q + C x^{-δ}
   ```

   where `K` is the smoothing kernel `w873176`. This is a zero-free-region
   statement in explicit-form: it says the weighted prime sum cannot
   concentrate, with width `δ`, uniformly in dyadic ranges.
3. `w979540` (`P/M98999.lean:12`) transfers `w536640` to `w238839`
   (`primeSumBound`, `P/M29208.lean:27`) using the second-difference kernel
   `smoothingKernel = w197371 ![12,-24,12] ![1,2,3] (primeIntegral …)`
   (`P/M29208.lean:70`) and the elementary estimate `12 log 4` bounds.
4. `w085564` (`P/M58923.lean:12`) assembles over the Galois closure of the
   given `K` (`w723916 K`, `w645951 L K'`, `w188393 e`) to conclude
   `w697485`.

The objects in `P/M29208.lean` make the shape precise: `IsPrimeWeights`
(line 18, `sh ≥ 0`, `∑ sh ≤ 1`, finite exceptional set), `denseInPrimes`
(line 23), `vonMangoldtSum` (line 64), `primeIntegral` (line 67) and
`smoothingKernel` (line 70).

## The field package `w568843` (what the Core supplies)

`P/M66326.lean:14` (`fieldPackage`) is a structure with five fields.
Translated:

| field | statement | meaning |
|---|---|---|
| `arith` | `∃ A : v746865, w230002 A ∧ w347031 A` | a curve datum `A` whose submodule maps are sup-preserving (`P/M04735.lean:28`) and whose volume is Frobenius-invariant (`P/M22030.lean:52`) |
| `degree` | `∀ A, Nonempty (v622112 A)` | every curve has a degree datum |
| `w727006` | `∀ A d, d.w339979 2000` | a height certificate with constant 2000 (`P/M69642.lean:147`, a Core structure bundling `d.w… C` properties) |
| `w012600` | `w356041` | `∀ p, v383305 p = Set.Ioo 1 p` and `∀ p η l, w478944 p η l ↔ 7 ≤ p ∧ 0 < η < 1/4 ∧ 1 ≤ lo η l ∧ v579514 η l ≤ p` (`P/M04735.lean:19`): the Core.WittPoly filtration `v383305` and the Core.Random weight predicates |
| `baseChange` | `w370318` | for every Galois `L` and integral basis, there is a model `w613781` whose submodules match `A`'s, are dense (`w919496.v560712 S S' < ε`, Core.ValLattice), and satisfy the norm identity `A.w546686 ℓ (norm a) (e S) = padicValInt ℓ (Norm a) · ofReal (w322504.w553964 S)` (Core.RelSubSystem volume) |

The package is proved field by field:

- `arith`: `P/M20829.lean:13` (`w579531`) from the Core statement
  `w569298 : w357961.w016441` (`P/M44547.lean:17`).
- `degree` and `w727006`: from `w505422 : w771794` (`P/M44547.lean:34`),
  the package without base change (`P/M18687.lean:11`).
- `baseChange`: `P/M43707.lean:14` (`w217933`) from the degree field.
- finally `w257672 : w568843` (`P/M26845.lean:17`) assembles them, and
  `w578280 : w883580.w697485`-producing chain starts from `w442776 w257672`.

So `w568843` is a bundle of *arithmetic-geometric data for a curve with an
explicit height bound*, built on Core's lattice/measure structures.

## Core and Q discharge

`P/M44547.lean` and `P/M27266.lean` are where the system meets the Core:

- `P/M44547.lean:17` `w569298 : w357961.w016441` is a Core statement
  (`w016441` under `w357961`), proved from `w357961.v810778.w423685.w549186`
  and `w357961.v174784.v452872`.
- `P/M44547.lean:21` `w211205 : ∃ A, w230002 A` and line 34
  `w505422 : w771794`.
- `P/M27266.lean` proves statements inside `namespace w357961`:
  line 17 `w530795.w480488` (an LUB statement for the lattice-variable space
  `w530795 M T`, using `w322504`, `v556251`, `v767560`), line 22
  `w530795.v485645` (a `w877358` instance), line 36
  `v359527.w606551 : Nonempty v746865` and line 65 `w811547`.

The broader ERH closure reaches `Core.Random` (433 modules, first at depth
5), `Core.LatticeVar` (52), `Core.WittPoly` (27), `Core.ConeMetric` (12) and
`Core.InnerCone` (15) at depth 6 (Phase 6A counts). The package `w356041`
cites `Core.WittPoly.v383305` and `Core.Random.{w478944,lo,v579514}`
directly; `w178017` (`P/M04735.lean:80`) stores `core : ∀ P, Core (A.res P)`,
Witt `digits` and a `sys` membership, all Core.WittPoly.

### The Walsh covering argument (`w026558`)

`P/M32970.lean` defines a tensor-network model of the rectangle indicator
`rectangleIndicator N x = if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0`
(line 11), a `TensorNet` structure (line 14) with evaluation `eval`
(line 20), and `TensorApprox N J θ acc` (line 24): the indicator `θ·` is
approximated within `acc` by `J` tensor-network terms plus an integer.

`tensorRankBound` (`w026558`, line 28) says there are `δ, C > 0` with,
for infinitely many `N`, no approximation with `J ≤ 2^(δN)` and accuracy
`2^(-CN)`; `tensorRankBoundHalf` (line 32) is the `θ = 1/2` variant, and
`w905047` (line 73) derives the former from the latter. This is a
**tensor-rank lower bound** for the rectangle indicator.

`P/M84683.lean` supplies the analytic bounds: `tensorApprox_bound`
(line 24: from `¬ w219943 O` an approximation with `J ≤ exp(ηn)`), the
consequence `tensorRankBound_apply` (`w026558 → w219943` at the instance
`testMajorant = w724855.w670384 3`, line 75/91) and
`w499401_of_not_majorant` (line 118). The `w724855` structure
(`P/M64375.lean:49`) is a class of majorants: functions `ℝ → ℝ` closed under
constants, max and a linear scaling law.

`P/M84849.lean` proves the Walsh/Hadamard estimates: a subset `S` of the cube
`Cube k` with a spanning family of shifts `g : Fin D → Cube k` satisfies
`D * min #S #(¬S) ≤ 2 * #{pairs where S flips}` (lines 53, 77), and the
spanning family `exists_walshCover` is constructed (lines 16, 89). These use
Q's Walsh matrix `w049739` (`Q.Kernel.WalshFourier`, `Q.M15507`). The chain
`P/M91195 → P/M37296 → P/M12252` turns `¬ tensorRankBound` into a
contradiction with these covering bounds (`w457423`, `w673479`, `w637297`).

### How `w442776` turns the package into `w697485`

`fieldPackage` gives explicit height data (`w178017`) with arbitrarily large
height (`w135404`). The height controls the weighted prime sums via the Core
structures (Witt membership, lattice variables, cone geometry), yielding the
explicit-formula bound `w536640` for every `δ < 1/2`; the transfer
`w979540` and the assembly `w085564` then give `w697485`. The last step to
ERH is the functional-equation argument of `P/M33739.lean` above.

## Artin holomorphy

`P/M05175.lean:35` (`w347739`) proves `ArtinHeckeFactorization` (`w986402`)
from `hH : w632576` (Hecke L-functions), `hR : w590000` (Artin-Hecke
reciprocity), `w512847 : w230043` (functional equation),
`w051453 : w883580.w697485` (nonvanishing) and `hG : w550716`. It first
equates the Artin L-series with a Hecke L-series of the Galois closure `M`
(`w669657`, line 23, via Frobenius), then splits on `finrank V = 1` and
applies `w942415` (`P/M29129.lean:197`) which produces the holomorphic
`f` and nonvanishing `g`. `w562178 : ArtinHolomorphy.Statement`
(`P/M13623.lean:13`) is the final assembly.

## Coverage and confidence

- **Read in full**: `P/M87040`, `M66326`, `M18687`, `M04735`, `M20829`,
  `M43707`, `M13249`, `M29208`, `M98999`, `M58923`, `M05175`,
  `M33739:66-110`, `M32970`, `M84683:24-118`, `M84849`, `M27266`, `M44547`.
- **Read partially / interface only**: the internals of `w942415`,
  `w525077`, `w420295`, `w661193`, `w694777`, `w099663`, `w107639`,
  `w848142`, `w723619`, `w723916`, `w645951`, the 489 declarations of
  `w920300.w296662.w565755`, and the `w387988` geometry under `P.M26845`.
- **Confidence**: the statement chains and field meanings are `high`
  (definitions were read verbatim); the mathematical gloss of
  `w536640`/`w238839` as explicit-formula zero-free-region bounds is
  `medium` (the statements are explicit, the analytic derivation was not
  line-by-line audited); the Walsh/tensor-rank gloss is `medium` from the
  definitions and the proved consequences.
- No Lean build was run.

## Regeneration

The names used here are curated by `tools/zeros_names.py` (29 modules,
202 declaration rows): `python3 tools/curate_zeros.py` prints `OK`, and the
full chain reproduces `maps/*.json` byte-identically.
