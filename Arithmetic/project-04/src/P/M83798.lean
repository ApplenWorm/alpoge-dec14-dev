module
public import P.M01398

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module

theorem w185951 {x : ℝ} (hx : 1 ≤ x) (m : ℕ) :
    log x ^ m ≤ (8 * m) ^ m * x ^ (1 / 8 : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1 / 8)
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have w554366 : (0 : ℝ) < 8 * m := by positivity
    set t := log x / (8 * m) with ht
    have w846707 : 0 ≤ t := div_nonneg (Real.log_nonneg hx) w554366.le
    have hte : t ≤ exp t := by linarith [Real.add_one_le_exp t]
    have w463900 : log x = 8 * m * t := by rw [ht]; field_simp
    have w462571 : t ^ m ≤ exp t ^ m := pow_le_pow_left₀ w846707 hte m
    have w354342 : exp t ^ m = x ^ (1 / 8 : ℝ) := by
      rw [← Real.exp_nat_mul, Real.rpow_def_of_pos (by linarith), w463900]
      congr 1
      ring
    rw [w463900, mul_pow, ← w354342]
    exact mul_le_mul_of_nonneg_left w462571 (by positivity)

end w387988
