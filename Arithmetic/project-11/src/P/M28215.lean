import P.M50334
section

noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140 w439130.v447140.v804606
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K]

theorem w846198 {N : ℕ} (T : Finset (FinitePlace K))
    (a : FinitePlace K → Fin N → ℕ) :
    ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤
      w940780 T a + Real.log (w285502 T) := by
  have w713276 : ∀ v : FinitePlace K, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≠ 0 := fun v => by
    have : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact v.maximalIdeal.ne_bot
    exact_mod_cast this
  unfold w940780 w285502
  rw [Real.log_prod (s := T) (f := fun v => (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
    (fun v _ => w713276 v), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have hl : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    apply Real.log_nonneg
    have : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by exact_mod_cast w713276 v
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have e : ((∑ i, a v i : ℕ) : ℝ) ≤ (((∑ i, a v i) - 1 : ℕ) : ℝ) + 1 := by
    have : ∑ i, a v i ≤ (∑ i, a v i) - 1 + 1 := by omega
    exact_mod_cast this
  rw [← Finset.sum_mul, ← Nat.cast_sum]
  calc ((∑ i, a v i : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
      ≤ ((((∑ i, a v i) - 1 : ℕ) : ℝ) + 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
        mul_le_mul_of_nonneg_right e hl
    _ = _ := by ring

end w403962.w560503
