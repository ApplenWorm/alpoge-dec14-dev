import P.M63639

noncomputable section
namespace w439130.w078010
open NumberField Module w439130.w906888 w439130.v274497
open w351061 (ht w647290)

private theorem w441119 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem w749507 : w085940 := by
  intro F _ _ n x₀ Y w597482 w573381
  have hS : 0 ≤ w647290 x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F :=
    add_nonneg (w293640 x₀) (div_nonneg (w441119 F) (Nat.cast_nonneg _))
  have hP : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * (w647290 x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) := by
    positivity
  refine ⟨?_, by linarith⟩
  have e : (1 + 1 / ((n : ℝ) + 1)) = (n + 2) / (n + 1) := by field_simp; ring
  have h1 : (n + 2) / (n + 1) * (w647290 x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) ≤ ht x₀ := by
    rw [← e]; linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
  unfold w481695 w836812
  rw [div_le_iff₀ (by positivity)]
  nlinarith [ht x₀]

end w439130.w078010
