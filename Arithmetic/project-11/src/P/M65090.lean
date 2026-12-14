import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace w403962

private theorem w467488 {u : ℝ} (hu : 0 ≤ u) : u ^ 2 ≤ Real.exp u := by
  have h : u ≤ Real.exp (u / 2) := by
    nlinarith [Real.quadratic_le_exp_of_nonneg (x := u / 2) (by linarith), sq_nonneg (u - 2)]
  calc u ^ 2 ≤ Real.exp (u / 2) ^ 2 := pow_le_pow_left₀ hu h 2
    _ = Real.exp u := by rw [← Real.exp_nat_mul]; ring_nf

theorem w237565 (t : ℝ) (K : ℕ) (hK : (K : ℝ) ^ 2 ≤ t) : t ^ K ≤ Real.exp t := by
  rcases Nat.eq_zero_or_pos K with rfl | hpos
  · simpa using Real.one_le_exp (le_trans (sq_nonneg _) hK)
  have hk : (0 : ℝ) < K := by exact_mod_cast hpos
  have htu : (K : ℝ) * (t / K) = t := by field_simp
  have hKu : (K : ℝ) ≤ t / K := by rw [le_div_iff₀ hk]; nlinarith
  have hu : 0 ≤ t / K := hk.le.trans hKu
  calc t ^ K = ((K : ℝ) * (t / K)) ^ K := by rw [htu]
    _ ≤ ((t / K) ^ 2) ^ K := pow_le_pow_left₀ (by positivity) (by nlinarith) K
    _ ≤ Real.exp (t / K) ^ K := pow_le_pow_left₀ (by positivity) (w467488 hu) K
    _ = Real.exp t := by rw [← Real.exp_nat_mul, htu]

theorem w755538 : (1 : ℝ) ≤ Real.log 3 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  exact Real.exp_one_lt_three.le

end w403962
