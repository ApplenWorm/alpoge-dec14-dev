module
public import P.M01098

@[expose] public section

noncomputable section
namespace w439130.w979832.w993584

theorem w621916 : w116763 := by
  intro K K' hle hK n m hm r hr S hS hdiff
  have w313138 : 0 ≤ (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := by positivity
  have hcast : (K n : ℝ) ≤ (K' n : ℝ) := by exact_mod_cast hle n
  calc (S.card : ℝ)
      ≤ (K n : ℝ) * (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := hK n m hm r hr S hS hdiff
    _ ≤ (K' n : ℝ) * (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hcast w313138

end w439130.w979832.w993584
