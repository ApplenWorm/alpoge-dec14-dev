module
public import P.M04352

@[expose] public section

namespace w387988.w875162.w445806

open Real

namespace w299297

theorem w680998 (p T : ℕ) (hp : 1 ≤ p) (hT : 1 ≤ T) (w337249 : T ≤ p ^ 2) :
    Real.log (7 * (p : ℝ) ^ 10 * (14 * (T : ℝ) ^ 2) ^ T) ≤ 19 * T * (1 + Real.log p) := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have w182142 : (T : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast w337249
  have lp : 0 ≤ Real.log p := Real.log_nonneg hp'
  have w864910 : Real.log T ≤ 2 * Real.log p := by
    have h2 := Real.log_le_log (by linarith) w182142
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith
  have w180261 : Real.log 7 ≤ 6 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 by norm_num)
    linarith
  have w371841 : Real.log 14 ≤ 13 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 14 by norm_num)
    linarith
  have hpos : (0 : ℝ) < p := by linarith
  have w735590 : (0 : ℝ) < T := by linarith
  have hL : Real.log (7 * (p : ℝ) ^ 10 * (14 * (T : ℝ) ^ 2) ^ T) =
      Real.log 7 + 10 * Real.log p + T * (Real.log 14 + 2 * Real.log T) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  rw [hL]
  nlinarith [mul_le_mul_of_nonneg_left w864910 w735590.le, mul_le_mul_of_nonneg_left w371841 w735590.le,
    mul_le_mul_of_nonneg_left hT' lp]

end w299297

theorem w150787 : w299297 := by
  intro d p T h hp hT w337249 hh
  have hL := w299297.w680998 p T hp hT w337249
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have lp : 0 ≤ Real.log p := Real.log_nonneg hp'
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hS : v563462 d h p = 10 ^ 8 + 10 ^ 4 * d * (h + Real.log p + 1) := rfl
  set S := v563462 d h p
  set x : ℝ := d * (1 + Real.log p) with hx
  have hx0 : 0 ≤ x := by positivity
  have hxS : 10 ^ 4 * x ≤ S := by
    rw [hS, hx]
    nlinarith [mul_nonneg hd hh]
  have w496678 : 10 ^ 8 ≤ S := by
    rw [hS]
    have : 0 ≤ (d : ℝ) * (h + Real.log p + 1) := by positivity
    linarith
  have w718289 : (d : ℝ) * Real.log (7 * (p : ℝ) ^ 10 * (14 * (T : ℝ) ^ 2) ^ T) ≤ 19 * T * x := by
    rw [hx]
    nlinarith [mul_le_mul_of_nonneg_left hL hd]
  have w318454 : (T : ℝ) * (10 ^ 4 * x) ≤ T * S := mul_le_mul_of_nonneg_left hxS (by linarith)
  have hST : S * (T + 3) ≤ S * (4 * T) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have w756372 : 10 ^ 8 * (S * T) ≤ S * (S * T) :=
    mul_le_mul_of_nonneg_right w496678 (by nlinarith)
  nlinarith

end w387988.w875162.w445806
