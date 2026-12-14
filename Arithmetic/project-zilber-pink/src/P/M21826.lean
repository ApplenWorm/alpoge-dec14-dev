module
public import Mathlib

@[expose] public section

noncomputable section
namespace w883580.w944858

theorem w374996 {S L : ℝ} (hS : 100 ≤ S) (hL : 2 ≤ L) (w463900 : Real.log S ≤ L) :
    20 * Real.sqrt L * Real.sqrt (1 + Real.log (Real.sqrt L * S)) + 2 ≤ 100 * L ^ 2 := by
  have w262360 : 0 < L := by linarith
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.2 w262360
  have w341834 : Real.log L ≤ L := by
    have := Real.log_le_sub_one_of_pos w262360
    linarith
  have h1 : Real.log (Real.sqrt L * S) ≤ L / 2 + L := by
    rw [Real.log_mul hsL.ne' (by linarith), Real.log_sqrt w262360.le]
    linarith
  have h2 : 1 + Real.log (Real.sqrt L * S) ≤ 2 * L := by linarith
  have h3 : Real.sqrt (1 + Real.log (Real.sqrt L * S)) ≤ Real.sqrt (2 * L) := Real.sqrt_le_sqrt h2
  have h4 : Real.sqrt L * Real.sqrt (2 * L) = Real.sqrt 2 * L := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (Real.sqrt 2), ← mul_assoc,
      Real.mul_self_sqrt w262360.le]
    ring
  have h5 : Real.sqrt 2 ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  calc 20 * Real.sqrt L * Real.sqrt (1 + Real.log (Real.sqrt L * S)) + 2
      ≤ 20 * Real.sqrt L * Real.sqrt (2 * L) + 2 := by gcongr
    _ = 20 * (Real.sqrt 2 * L) + 2 := by rw [mul_assoc, h4]
    _ ≤ 20 * (2 * L) + 2 := by gcongr
    _ ≤ 100 * L ^ 2 := by nlinarith

theorem w651034 {S : ℝ} (hS : 1 ≤ S) : 1 / S ≤ S ^ (-(1 / 2) : ℝ) := by
  have hS0 : 0 < S := by linarith
  rw [one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hS (by norm_num)

theorem w180808 {L S : ℝ} (hL : 1 ≤ L) {c : ℕ} (h : L ^ (c + 1) ≤ S) : L ^ c ≤ S :=
  le_trans (pow_le_pow_right₀ hL (Nat.le_succ c)) h

theorem w946167 {S P b k : ℝ} (hS : 1 ≤ S) (hP : 0 < P) (hb : 8 * P * S ^ 21 ≤ b) (hk : k ≤ P) (w532320 : 0 ≤ k) :
    (6 * P + 2 * k) / b ≤ S⁻¹ ^ 20 := by
  have hS0 : 0 < S := by linarith
  have w055743 : 0 < b := lt_of_lt_of_le (by positivity) hb
  rw [div_le_iff₀ w055743, inv_pow]
  have h1 : 6 * P + 2 * k ≤ 8 * P := by linarith
  have h2 : 8 * P ≤ (S ^ 20)⁻¹ * b := by
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    have : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ hS (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 8 * P)]
  linarith

theorem w928343 {S : ℝ} (hS : 16 ≤ S) : 2 * S ^ (1 / 4 : ℝ) ≤ S := by
  have hS0 : 0 ≤ S := by linarith
  set t := S ^ (1 / 4 : ℝ) with ht
  have w846707 : 0 ≤ t := Real.rpow_nonneg hS0 _
  have h4 : t ^ 4 = S := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hS0]
    norm_num
  have w342257 : 2 ≤ t := by
    by_contra h
    push_neg at h
    have : t ^ 4 < 2 ^ 4 := by gcongr
    linarith
  nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) w342257 3]

end w883580.w944858
