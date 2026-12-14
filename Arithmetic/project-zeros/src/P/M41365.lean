module

public import Mathlib

@[expose] public section

namespace w920300.w351531

theorem v524025 {x d I Z N S : ℝ} (hx : 100 * (d + 1) ≤ x) (hd : 1 ≤ d) (hI : 1 ≤ I) (w512847 : x ^ 120 ≤ Z)
    (hN : N ^ 2 ≤ I * x ^ 4) (w595136 : 0 ≤ N) (hS0 : 0 ≤ S) (hS : S ^ 2 ≤ 16 * I * d * (x ^ 25)⁻¹ + Z⁻¹) :
    Z⁻¹ + N * S ≤ I * (x ^ 9)⁻¹ := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have w019127 : 0 < Z := lt_of_lt_of_le (by positivity) w512847
  have w222497 : Z⁻¹ ≤ (x ^ 120)⁻¹ := inv_anti₀ (by positivity) w512847
  have w429335 : (x ^ 120)⁻¹ ≤ (x ^ 25)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hx1 (by norm_num))
  have w004267 : (x ^ 120)⁻¹ ≤ (x ^ 9)⁻¹ / 2 := by
    have h1 : x ^ 120 = x ^ 9 * x ^ 111 := by rw [← pow_add]
    have h2 : x ≤ x ^ 111 := le_self_pow₀ hx1 (by norm_num)
    have h3 : 2 * x ^ 9 ≤ x ^ 120 := by rw [h1]; nlinarith [pow_pos hx0 9]
    have h4 : (2 * x ^ 9)⁻¹ = (x ^ 9)⁻¹ / 2 := by rw [mul_inv, div_eq_mul_inv]; ring
    rw [← h4]
    exact inv_anti₀ (by positivity) h3
  have hS' : S ^ 2 ≤ 17 * I * d * (x ^ 25)⁻¹ := by
    have h1 : (x ^ 25)⁻¹ ≤ I * d * (x ^ 25)⁻¹ := le_mul_of_one_le_left (by positivity) (by nlinarith)
    nlinarith
  have w728137 : (N * S) ^ 2 ≤ (I * (x ^ 9)⁻¹ / 2) ^ 2 := by
    rw [mul_pow]
    have h1 : N ^ 2 * S ^ 2 ≤ (I * x ^ 4) * (17 * I * d * (x ^ 25)⁻¹) :=
      mul_le_mul hN hS' (sq_nonneg _) (by positivity)
    have h2 : (I * x ^ 4) * (17 * I * d * (x ^ 25)⁻¹) = I ^ 2 * ((x ^ 9)⁻¹) ^ 2 * (17 * d / x ^ 3) := by
      field_simp
    have h3 : 17 * d / x ^ 3 ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have : 100 * (d + 1) ≤ x ^ 3 := hx.trans (le_self_pow₀ hx1 (by norm_num))
      nlinarith
    calc N ^ 2 * S ^ 2 ≤ I ^ 2 * ((x ^ 9)⁻¹) ^ 2 * (17 * d / x ^ 3) := h1.trans_eq h2
      _ ≤ I ^ 2 * ((x ^ 9)⁻¹) ^ 2 * (1 / 4) := by gcongr
      _ = (I * (x ^ 9)⁻¹ / 2) ^ 2 := by ring
  have w790653 : N * S ≤ I * (x ^ 9)⁻¹ / 2 :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).1 w728137
  have w134803 : (x ^ 9)⁻¹ / 2 ≤ I * (x ^ 9)⁻¹ / 2 := by
    have : (x ^ 9)⁻¹ ≤ I * (x ^ 9)⁻¹ := le_mul_of_one_le_left (by positivity) hI
    linarith
  linarith

end w920300.w351531
