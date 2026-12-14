module

public import P.M71816

@[expose] public section

noncomputable section

open Filter Real w920300.v493898.w411873.w550850

namespace w920300.v493898.w411873.w027411

theorem w187293 (A c₀ x : ℝ) (hA : 0 ≤ A) (hc : 8 * A + 40 ≤ c₀) (hx : 2 ^ 11 ≤ x) :
    (2 : ℝ) ^ (⌈(2 * A + 7) * logb 2 x⌉₊ + 10) ≤ (x ^ c₀) ^ ((1 : ℝ) / 4) := by
  have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hg := w083259 (2 * A + 7) x (by linarith) hx1
  rw [← rpow_mul hx0.le]
  have e : x ^ (2 * A + 7 + 3) ≤ x ^ (c₀ * (1 / 4)) := rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have e2 : x ^ (2 * A + 7 + 3) = x ^ (2 * A + 7) * x ^ 3 := by rw [rpow_add hx0, w031317]
  have w694113 : x ≤ x ^ 3 := by
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ x - 1) hx0.le)
      (by linarith : (0 : ℝ) ≤ x + 1)]
  have hp : 0 ≤ x ^ (2 * A + 7) := rpow_nonneg hx0.le _
  have w033666 : (2 : ℝ) ^ 11 * x ^ (2 * A + 7) ≤ x ^ 3 * x ^ (2 * A + 7) :=
    mul_le_mul_of_nonneg_right (le_trans hx w694113) hp
  calc _ ≤ (2 : ℝ) ^ 11 * x ^ (2 * A + 7) := hg
    _ ≤ x ^ 3 * x ^ (2 * A + 7) := w033666
    _ = x ^ (2 * A + 7 + 3) := by rw [e2, mul_comm]
    _ ≤ _ := e

theorem w717903 (A x : ℝ) (hA : 0 ≤ A) (hx : 2 ^ 11 ≤ x) :
    (2 : ℝ) ^ (⌈(2 * A + 7) * logb 2 x⌉₊ + 10) ≤ x ^ (2 * A + 8) := by
  have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hg := w083259 (2 * A + 7) x (by linarith) hx1
  have hp : 0 ≤ x ^ (2 * A + 7) := rpow_nonneg hx0.le _
  have e : x ^ (2 * A + 8) = x ^ (2 * A + 7) * x := by
    rw [show 2 * A + 8 = (2 * A + 7) + 1 by ring, rpow_add hx0, rpow_one]
  rw [e]
  calc _ ≤ (2 : ℝ) ^ 11 * x ^ (2 * A + 7) := hg
    _ ≤ x * x ^ (2 * A + 7) := mul_le_mul_of_nonneg_right hx hp
    _ = _ := mul_comm _ _

theorem w597826 (A x : ℝ) (hA : 0 ≤ A) (hx : 2 ^ 11 ≤ x) :
    x ^ (-(2 * A + 8)) ≤ 1 / (2 : ℝ) ^ (⌈(2 * A + 7) * logb 2 x⌉₊ + 10) := by
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx
  rw [rpow_neg hx0.le, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by positivity) (w717903 A x hA hx)

theorem w237188 (A x : ℝ) (hA : 0 ≤ A) (hx : 2 ^ 11 ≤ x) : x ^ (-(2 * A + 8)) ≤ 1 / 50 := by
  have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
  have hx0 : (0 : ℝ) < x := by linarith
  rw [rpow_neg hx0.le, inv_eq_one_div]
  have h : x ^ (1 : ℝ) ≤ x ^ (2 * A + 8) := rpow_le_rpow_of_exponent_le hx1 (by linarith)
  rw [rpow_one] at h
  exact one_div_le_one_div_of_le (by norm_num) (le_trans (le_trans (by norm_num) hx) h)

theorem w401436 (aQ c₀ x : ℝ) (hc : |aQ| + 40 ≤ c₀) (hx : 1 ≤ x) : x ^ aQ ≤ (x ^ c₀) ^ 7 := by
  have hx0 : (0 : ℝ) < x := by linarith
  have h7 : (x ^ c₀) ^ 7 = x ^ (c₀ * 7) := by
    rw [← rpow_mul_natCast hx0.le]; norm_num
  rw [h7]
  exact rpow_le_rpow_of_exponent_le hx (by linarith [le_abs_self aQ, abs_nonneg aQ])

theorem w745899 (aQ c₀ x : ℝ) (hc : |aQ| + 40 ≤ c₀) (hx : 1 ≤ x) :
    Real.sqrt (x ^ aQ) ≤ x ^ (100 * c₀) := by
  have hx0 : (0 : ℝ) < x := by linarith
  rw [sqrt_eq_rpow, ← rpow_mul hx0.le]
  exact rpow_le_rpow_of_exponent_le hx (by linarith [le_abs_self aQ, abs_nonneg aQ])

theorem w544672 (c₀ x D : ℝ) (hx : 1 ≤ x) (hD : D ≤ x ^ (c₀ - 3)) : D * x ^ 3 ≤ x ^ c₀ := by
  have hx0 : (0 : ℝ) < x := by linarith
  have e : x ^ c₀ = x ^ (c₀ - 3) * x ^ 3 := by rw [← w031317, ← rpow_add hx0, sub_add_cancel]
  rw [e]
  exact mul_le_mul_of_nonneg_right hD (by positivity)

theorem w585471 (x : ℝ) (hx : 1 ≤ x) (w899229 : 51 ≤ x ^ (0.1 : ℝ)) : 50 * x ^ (0.9 : ℝ) + 1 ≤ x := by
  have hx0 : (0 : ℝ) < x := by linarith
  have e : x ^ (0.9 : ℝ) * x ^ (0.1 : ℝ) = x := by rw [← rpow_add hx0]; norm_num
  have h1 : 1 ≤ x ^ (0.9 : ℝ) := one_le_rpow hx (by norm_num)
  have h2 := mul_le_mul_of_nonneg_left w899229 (by linarith : (0 : ℝ) ≤ x ^ (0.9 : ℝ))
  linarith

theorem w730953 (a x : ℝ) (c : ℕ) (hx : 2 ≤ x) (hc : |a| + 3 ≤ (c : ℝ)) : x ^ a + 1 ≤ x ^ c := by
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  rw [← rpow_natCast]
  have h1 : x ^ a ≤ x ^ |a| := rpow_le_rpow_of_exponent_le hx1 (le_abs_self a)
  have h2 : 1 ≤ x ^ |a| := one_le_rpow hx1 (abs_nonneg a)
  have h3 : x ^ (|a| + 1) ≤ x ^ (c : ℝ) := rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have e : x ^ (|a| + 1) = x ^ |a| * x := by rw [rpow_add hx0, rpow_one]
  have h4 : 2 * x ^ |a| ≤ x ^ |a| * x := by nlinarith
  linarith

end w920300.v493898.w411873.w027411
