module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace w920300.v468098.v426013.w865860

theorem v050269 {x h C E Θ S P q : ℝ} {n M : ℕ} (hx : 1 ≤ x) (hh : 0 ≤ h) (hC : 0 ≤ C) (hS0 : 0 ≤ S)
    (hS : S ≤ M * (5 * x)) (w432594 : (M : ℝ) ≤ P) (w190203 : 0 ≤ q) (hq : q ≤ x ^ 2) (w076856 : 0 ≤ E)
    (hE : E ≤ (n : ℝ) ^ 3) (hnx : (n : ℝ) ≤ x) (w660189 : 5 + 2 * C ≤ x) (w812891 : P * x ^ 4 ≤ Θ) :
    h * S * q + C * h * M * (E + n ^ 2) ≤ h * Θ := by
  have hx0 : 0 ≤ x := by linarith
  have w646646 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hx2 : 0 ≤ x ^ 2 := by positivity
  have hx3 : x ^ 2 ≤ x ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left hx hx2]
  have hn2 : (n : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ w143865 hnx 2
  have hn3 : (n : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ w143865 hnx 3
  have h1 : S * q ≤ (M * (5 * x)) * x ^ 2 := mul_le_mul hS hq w190203 (by positivity)
  have h2 : E + (n : ℝ) ^ 2 ≤ 2 * x ^ 3 := by linarith
  have h3 : C * M * (E + (n : ℝ) ^ 2) ≤ C * M * (2 * x ^ 3) :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg hC w646646)
  have h4 : (M : ℝ) * x ^ 3 * (5 + 2 * C) ≤ M * x ^ 3 * x :=
    mul_le_mul_of_nonneg_left w660189 (by positivity)
  have h5 : (M : ℝ) * x ^ 4 ≤ P * x ^ 4 := mul_le_mul_of_nonneg_right w432594 (by positivity)
  have e1 : (M : ℝ) * (5 * x) * x ^ 2 + C * M * (2 * x ^ 3) = M * x ^ 3 * (5 + 2 * C) := by ring
  have e2 : (M : ℝ) * x ^ 3 * x = M * x ^ 4 := by ring
  have key : S * q + C * M * (E + (n : ℝ) ^ 2) ≤ Θ := by linarith
  calc h * S * q + C * h * M * (E + (n : ℝ) ^ 2) = h * (S * q + C * M * (E + (n : ℝ) ^ 2)) := by ring
    _ ≤ h * Θ := mul_le_mul_of_nonneg_left key hh

end w920300.v468098.v426013.w865860
