module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace w920300.v173046.w554097

theorem w268579 {a G r ρ : ℝ} (ha : 10 ^ 5 ≤ a) (hG : a ^ 1000 ≤ G) (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    (hra : r + ρ ≤ a) :
    a ^ 10 * G + 20 * (r + ρ + 1) * a * (1 + Real.log (a / (2 * a ^ 10 * G)⁻¹)) + r + 1 ≤ 2 * a ^ 10 * G := by
  have w350689 : 1 ≤ a := le_trans (by norm_num) ha
  have ha0 : 0 < a := by linarith
  have w462571 : a ≤ a ^ 1000 := le_self_pow₀ w350689 (by norm_num)
  have w417284 : 1 ≤ G := le_trans (le_trans w350689 w462571) hG
  have w736210 : 0 < G := by linarith
  have w739633 : (0 : ℝ) < a ^ 20 := by positivity
  have w463900 : Real.log (a / (2 * a ^ 10 * G)⁻¹) = Real.log 2 + 11 * Real.log a + Real.log G := by
    rw [div_inv_eq_mul]
    have e : a * (2 * a ^ 10 * G) = 2 * a ^ 11 * G := by ring
    rw [e, Real.log_mul (by positivity) w736210.ne', Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    ring
  have w667311 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hla : Real.log a ≤ a := (Real.log_le_sub_one_of_pos ha0).trans (by linarith)
  have w300052 : 0 ≤ Real.log a := Real.log_nonneg w350689
  have w726199 : Real.log G ≤ G / a ^ 20 + 20 * a := by
    have e : Real.log G = Real.log (G / a ^ 20) + 20 * Real.log a := by
      rw [Real.log_div w736210.ne' w739633.ne', Real.log_pow]
      push_cast
      ring
    have h1 := Real.log_le_sub_one_of_pos (div_pos w736210 w739633)
    rw [e]
    linarith
  have w870095 : 0 ≤ Real.log G := Real.log_nonneg w417284
  set L := 1 + Real.log (a / (2 * a ^ 10 * G)⁻¹) with hL
  have w262360 : 0 ≤ L := by
    rw [hL, w463900]
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    linarith
  have w836084 : L ≤ 2 + 31 * a + G / a ^ 20 := by
    rw [hL, w463900]
    linarith
  have hK : 20 * (r + ρ + 1) * a ≤ 40 * a ^ 2 := by nlinarith
  have s1 : 20 * (r + ρ + 1) * a * L ≤ 40 * a ^ 2 * L := mul_le_mul_of_nonneg_right hK w262360
  have s2 : 40 * a ^ 2 * L ≤ 40 * a ^ 2 * (2 + 31 * a + G / a ^ 20) :=
    mul_le_mul_of_nonneg_left w836084 (by positivity)
  have w624511 : 40 * a ^ 2 * (G / a ^ 20) ≤ G := by
    have e : 40 * a ^ 2 * (G / a ^ 20) = (40 / a ^ 18) * G := by
      field_simp
    rw [e]
    have w643135 : 40 ≤ a ^ 18 := le_trans (by linarith) (le_self_pow₀ w350689 (by norm_num))
    have hq : 40 / a ^ 18 ≤ 1 := (div_le_one (by positivity)).2 w643135
    exact mul_le_of_le_one_left w736210.le hq
  have w886459 : 40 * a ^ 2 * (2 + 31 * a) + a + 1 ≤ a ^ 4 := by
    have h3 : 0 ≤ a ^ 3 := by positivity
    have w033666 : a ^ 4 = a * a ^ 3 := by ring
    have w773225 : a ≤ a ^ 3 := le_self_pow₀ w350689 (by norm_num)
    have w158765 : a ^ 2 ≤ a ^ 3 := pow_le_pow_right₀ w350689 (by norm_num)
    have w510133 : 1322 * a ^ 3 ≤ a * a ^ 3 := mul_le_mul_of_nonneg_right (by linarith) h3
    nlinarith
  have w407511 : a ^ 4 ≤ G := le_trans (pow_le_pow_right₀ w350689 (by norm_num)) hG
  have w215507 : 2 * G ≤ a ^ 10 * G := by
    have : (2 : ℝ) ≤ a ^ 10 := le_trans (by linarith) (le_self_pow₀ w350689 (by norm_num))
    exact mul_le_mul_of_nonneg_right this w736210.le
  have e2 : 40 * a ^ 2 * (2 + 31 * a + G / a ^ 20) = 40 * a ^ 2 * (2 + 31 * a) + 40 * a ^ 2 * (G / a ^ 20) := by
    ring
  linarith

end w920300.v173046.w554097
