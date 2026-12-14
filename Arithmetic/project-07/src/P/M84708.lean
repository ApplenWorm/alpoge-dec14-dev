module
public import P.M13287

@[expose] public section

noncomputable section
namespace w439130.w979832.w993584

theorem w213807 : w504794 := by
  intro m₀ w454613 n m hm r hr S hS hdiff
  have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hbound := w454613 (1 / ((n : ℝ) + 1)) hε m hm r hr S hS hdiff
  have w313138 : 0 ≤ (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := by positivity
  have hceil : w975456 m₀ (1 / ((n : ℝ) + 1)) ≤ (⌈w975456 m₀ (1 / ((n : ℝ) + 1))⌉₊ : ℝ) := Nat.le_ceil _
  calc (S.card : ℝ)
      ≤ w975456 m₀ (1 / ((n : ℝ) + 1)) * (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := hbound
    _ ≤ (⌈w975456 m₀ (1 / ((n : ℝ) + 1))⌉₊ : ℝ) * (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hceil w313138

end w439130.w979832.w993584
