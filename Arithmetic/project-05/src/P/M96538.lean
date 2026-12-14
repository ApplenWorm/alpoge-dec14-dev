module
public import P.M29757

public section

namespace w387988

open w351061

theorem w857864 : w353469 := by
  intro hprim ε K _ hK a b y ha hb hab hy
  have w062432 : (w856042 (a * b * (a + b)) : ℝ) ≤ (4 : ℝ) ^ y := by
    exact_mod_cast hprim _ y (by positivity) hy
  have hc := hK a b (a + b) ha hb hab rfl
  have hK0 : 0 ≤ K := by
    by_contra h
    have : K * (w856042 (a * b * (a + b)) : ℝ) ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_le.mp h).le (by positivity)
    have : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by positivity
    linarith
  calc ((a + b : ℕ) : ℝ) ≤ K * (w856042 (a * b * (a + b)) : ℝ) ^ (1 + ε) := hc
    _ ≤ K * ((4 : ℝ) ^ y) ^ (1 + ε) := by gcongr
    _ = K * (4 : ℝ) ^ ((y : ℝ) * (1 + ε)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

end w387988
