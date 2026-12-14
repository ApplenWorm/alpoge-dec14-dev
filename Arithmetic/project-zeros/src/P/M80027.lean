module

public import Mathlib

@[expose] public section

noncomputable section

namespace w920300.v476208.w834809

theorem w140324 {T e w357067 Hc w524790 : ℝ} (hT : 100 ≤ T) (he0 : 0 ≤ e) (he : e * T ^ 20 ≤ 1)
    (hs : w357067 ≤ 2 * T) (hc : Hc ≤ 2 * T) (hg : w524790 ≤ 2 * T) :
    1 / T + 2 * (50 * e) +
        √(2 * (2 * T ^ 3 * ((T ^ 10)⁻¹ + 50 * e * √w357067) + T / (2 * T ^ 3) + 50 * e * (1 + T ^ 3) * √T +
          50 * e * √Hc)) +
        √(2 * ((T ^ 10)⁻¹ + 50 * e * √w524790) + 2 * (100 * e * T)) ≤ 10 / T := by
  have w404670 : 0 < T := by linarith
  have w857782 : 1 ≤ T := by linarith
  have hsq : ∀ {h : ℝ}, h ≤ 2 * T → √h ≤ T := by
    intro h hh
    calc √h ≤ √(T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = T := Real.sqrt_sq w404670.le
  have s1 := hsq hs
  have s2 := hsq hc
  have w624511 := hsq hg
  have w605006 : √T ≤ T := hsq (by linarith)
  have s1' := Real.sqrt_nonneg w357067
  have s2' := Real.sqrt_nonneg Hc
  have w410485 := Real.sqrt_nonneg w524790
  have w271396 := Real.sqrt_nonneg T
  have w749456 : (1000 : ℝ) ≤ T ^ 14 := by
    calc (1000 : ℝ) ≤ 100 ^ 14 := by norm_num
      _ ≤ T ^ 14 := pow_le_pow_left₀ (by norm_num) hT 14
  have w911673 : e * T ^ 6 ≤ 1 / 1000 := by
    have w240912 : 0 ≤ e * T ^ 6 := by positivity
    have : e * T ^ 6 * T ^ 14 ≤ 1 := by rw [mul_assoc, ← pow_add]; exact he
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have w798747 : (1000 : ℝ) ≤ T ^ 5 := by
    calc (1000 : ℝ) ≤ 100 ^ 5 := by norm_num
      _ ≤ T ^ 5 := pow_le_pow_left₀ (by norm_num) hT 5
  have ho : (T ^ 10)⁻¹ * T ^ 5 ≤ 1 / 1000 := by
    rw [show (T ^ 10)⁻¹ * T ^ 5 = (T ^ 5)⁻¹ by field_simp]
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) w798747
  have w687105 : (T ^ 10)⁻¹ * T ^ 2 ≤ (T ^ 10)⁻¹ * T ^ 5 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by norm_num)) (by positivity)
  have w828013 : T ^ 3 ≤ T ^ 6 := pow_le_pow_right₀ w857782 (by norm_num)
  have w902941 : T ≤ T ^ 6 := by simpa using pow_le_pow_right₀ w857782 (show 1 ≤ 6 by norm_num)
  have w883903 : e * T ^ 3 ≤ e * T ^ 6 := mul_le_mul_of_nonneg_left w828013 he0
  have w997023 : e * T ≤ e * T ^ 6 := mul_le_mul_of_nonneg_left w902941 he0
  have t2 : T ^ 3 * (e * √w357067) * T ^ 2 ≤ e * T ^ 6 := by
    have : T ^ 3 * (e * √w357067) * T ^ 2 = (e * T ^ 5) * √w357067 := by ring
    rw [this]
    calc (e * T ^ 5) * √w357067 ≤ (e * T ^ 5) * T := mul_le_mul_of_nonneg_left s1 (by positivity)
      _ = e * T ^ 6 := by ring
  have w823203 : e * (1 + T ^ 3) * √T * T ^ 2 ≤ 2 * (e * T ^ 6) := by
    have a1 : 1 + T ^ 3 ≤ 2 * T ^ 3 := by nlinarith [pow_le_pow_right₀ w857782 (show 0 ≤ 3 by norm_num)]
    calc e * (1 + T ^ 3) * √T * T ^ 2 ≤ e * (2 * T ^ 3) * T * T ^ 2 := by gcongr
      _ = 2 * (e * T ^ 6) := by ring
  have w748634 : e * √Hc * T ^ 2 ≤ e * T ^ 3 := by
    calc e * √Hc * T ^ 2 ≤ e * T * T ^ 2 := by gcongr
      _ = e * T ^ 3 := by ring
  have w874698 : e * √w524790 * T ^ 2 ≤ e * T ^ 3 := by
    calc e * √w524790 * T ^ 2 ≤ e * T * T ^ 2 := by gcongr
      _ = e * T ^ 3 := by ring
  have w762077 : T / (2 * T ^ 3) * T ^ 2 = 1 / 2 := by field_simp
  have hA : 2 * (2 * T ^ 3 * ((T ^ 10)⁻¹ + 50 * e * √w357067) + T / (2 * T ^ 3) + 50 * e * (1 + T ^ 3) * √T +
      50 * e * √Hc) ≤ (2 / T) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    have ex : 2 * (2 * T ^ 3 * ((T ^ 10)⁻¹ + 50 * e * √w357067) + T / (2 * T ^ 3) + 50 * e * (1 + T ^ 3) * √T +
        50 * e * √Hc) * T ^ 2 = 4 * ((T ^ 10)⁻¹ * T ^ 5) + 200 * (T ^ 3 * (e * √w357067) * T ^ 2) +
        2 * (T / (2 * T ^ 3) * T ^ 2) + 100 * (e * (1 + T ^ 3) * √T * T ^ 2) + 100 * (e * √Hc * T ^ 2) := by ring
    rw [ex]
    linarith
  have hB : 2 * ((T ^ 10)⁻¹ + 50 * e * √w524790) + 2 * (100 * e * T) ≤ (1 / T) ^ 2 := by
    rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
    have ex : (2 * ((T ^ 10)⁻¹ + 50 * e * √w524790) + 2 * (100 * e * T)) * T ^ 2 =
        2 * ((T ^ 10)⁻¹ * T ^ 2) + 100 * (e * √w524790 * T ^ 2) + 200 * (e * T ^ 3) := by ring
    rw [ex]
    linarith
  have w365380 := (Real.sqrt_le_sqrt hA).trans_eq (Real.sqrt_sq (by positivity))
  have w769371 := (Real.sqrt_le_sqrt hB).trans_eq (Real.sqrt_sq (by positivity))
  have w490110 : 2 * (50 * e) ≤ 1 / T := by
    rw [le_div_iff₀ w404670]; linarith
  have : 1 / T + 1 / T + 2 / T + 1 / T ≤ 10 / T := by
    have e1 : 1 / T + 1 / T + 2 / T + 1 / T = 5 / T := by ring
    rw [e1]
    exact div_le_div_of_nonneg_right (by norm_num) w404670.le
  linarith

end w920300.v476208.w834809
