module

public import P.M44989
import P.M06565
import P.M97999

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace v622112
open v746865
variable {A : v746865} (d : v622112 A) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
    [Fintype κ']
  {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem v454453 (hS : A.v968609 S) (hS' : A.v968609 S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} {g : Matrix ι
    ι' ℚ} {N : ℝ}
    (hN : 0 < N) (hg : w027489 g N) (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ v747052.Sub.v663963 (t' -
      t * g) ⊥)
    (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.w921249 S' t' ≤ d.w921249 S t + w322504.w553964 (M := A.M) (S.map t) * Real.log N +
      3 * w894435 (Fintype.card ι + Fintype.card ι') :=
  w529903.v454453 d hS hS' hN hg h₁ h₂ h₃
theorem w881442 (hS : A.v968609 S) (hS' : A.v968609 S') {t₁ : Matrix κ ι ℚ} {t₂ : Matrix κ' ι' ℚ} (t₃ :
    Matrix κ ι' ℚ)
    (h₁ : (S.map t₁ : A.M.Sub κ) = ⊤) (h₂ : (S'.map t₂ : A.M.Sub κ') = ⊤) :
    d.w921249 S t₁ + d.w921249 S' t₂ - w894435 (Fintype.card ι + Fintype.card ι') ≤
      d.w921249 (w550236 S S') (Matrix.fromBlocks t₁ t₃ 0 t₂) :=
  w529903.w881442 d hS hS' t₃ h₁ h₂
theorem w387355 [DecidableEq ι] (hS : A.v968609 S) (hS' : A.v968609 S') (t : Matrix κ ι ℚ) (t'
    : Matrix κ ι' ℚ)
    {x : ℚ} (hx : x ≠ 0) :
    d.w921249 (w550236 S S') (Matrix.fromCols t (x • t')) +
        d.w921249 (w550236 S S' ⊓ v747052.Sub.v663963 (Matrix.fromCols t (x • t')) ⊥)
          (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) =
      d.w921249 (w550236 S S') (Matrix.fromCols t t') +
        d.w921249 (w550236 S S' ⊓ v747052.Sub.v663963 (Matrix.fromCols t t') ⊥)
          (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) +
        w322504.w553964 (M := A.M) (S'.map t') * Real.log |(x : ℝ)| :=
  w529903.w387355 d hS hS' t t' hx
theorem w638775 [DecidableEq ι] {X : A.M.Sub (ι ⊕ ι')} (hX : A.v968609 X) :
    d.w921249 X (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ≤ w894435 (Fintype.card ι +
      Fintype.card ι') :=
  w529903.w638775 d hX
variable {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ} {U U' : A.M.Sub Unit}
theorem w209904 (h₀ : A.v968609 S₀) : d.w592511 S₀ t ⊥ = 0 :=
  d.w384732 (w529903.w481599 h₀ w870049) (eq_bot_iff.2 (v747052.Sub.w122697.2
    inf_le_right))
theorem w614856 : d.w592511 S₀ t ⊤ = d.w921249 S₀ t := by
  simp [w592511]
theorem w760739 (h₀ : A.v968609 S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.v968609 U) {q :
    ℚ} (hq : 0 < q)
    (hn : w027489 t q) : |d.w592511 S₀ t U - (d.w921249 S₀ t - d.w921249 (w550236 S₀ U) (Matrix.fromCols t (q •
      1)) +
      w322504.w553964 U * Real.log q)| ≤ 3 * w894435 (2 * Fintype.card ι + 1) :=
  w529903.w760739 d h₀ ht hU hq hn
theorem w418309 (h₀ : A.v968609 S₀) (hS' : A.v968609 S') {t' : Matrix Unit ι' ℚ} {g : Matrix ι
    ι' ℚ} {q : ℚ} (hq : q ≠ 0)
    (hg : w027489 g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S₀) (h₂ : S' ≤ v747052.Sub.v663963 (t' - q • (t * g))
      ⊥) :
    d.w921249 S' t' ≤ d.w592511 S₀ t (S'.map t') + w322504.w553964 (M := A.M) (S'.map t') * Real.log |(q : ℝ)| +
      3 * w894435 (Fintype.card ι + Fintype.card ι') :=
  w529903.w418309 d h₀ hS' hq hg h₁ h₂
theorem w884396 (h₀ : A.v968609 S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.v968609 U)
    (hU' : A.v968609 U') :
    (d.w592511 S₀ t U + d.deg U) + (d.w592511 S₀ t U' + d.deg U') + ∑' ℓ : Nat.Primes, Real.log ℓ *
      A.w640768 ℓ U U' -
      4 * Fintype.card ι ≤ (d.w592511 S₀ t (U ⊔ U') + d.deg (U ⊔ U')) + (d.w592511 S₀ t (U ⊓ U') + d.deg
        (U ⊓ U')) :=
  w529903.w884396 d h₀ ht hU hU'
theorem _root_.w357961.v746865.w627020 {z : A.M.F} (hz : A.w152852 z) (R : ℕ) : A.v968609 (w258429 z R)
    :=
  w739496 fun _ => hz.2 _
theorem _root_.w357961.v746865.w028186 {z : A.M.F} {R : ℕ} (hz : w904492.w327685 z R) {x : ℚ} (hx : x ≠ 0)
    :
    ((w258429 z R).map (w872344 x R) : A.M.Sub Unit) = ⊤ :=
  w529903.w028186 hz hx
theorem w224457 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : A.M.F) (R : ℕ) (x : ℚ), A.w152852 z → w904492.w327685 z R
    → 1 ≤ |x| →
    d.w921249 (w258429 z R) (w872344 x R) ≤ z.v463997 * Real.log |(x : ℝ)| + C * R ^ 2 * Real.log (2 *
      R) :=
  ⟨160, by norm_num, fun _ _ _ hfin hz hx => w529903.w224457 d hfin hz hx⟩
end v622112
end w357961
