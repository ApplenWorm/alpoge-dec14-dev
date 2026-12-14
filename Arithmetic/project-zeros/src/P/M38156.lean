module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace w883580.Field.v690086.w144253

theorem w778542 {T G e Λ R' N S K d c : ℝ} (hT : 100 ≤ T) (w743664 : T ≤ G) (he : 0 < e) (he1 : e ≤ 1 / T)
    (hΛ : (G / e) ^ 20 ≤ Λ) (hR' : 0 ≤ R') (w892825 : R' ≤ 10 * T ^ 2 / e) (w595136 : 0 ≤ N) (hN : N ≤ T)
    (hc0 : 0 ≤ c) (hc : c ≤ T) (w579870 : 0 ≤ d) (hd : d ≤ T) (hS : S = G + R' + 2) (hK : K = e ^ 2 / (8 * S)) :
    1 / 10 + d * (G + c * (N + 1) + c * S * (2 * S / e)) / (K * Λ) < 1 := by
  have w404670 : 0 < T := by linarith
  have w736210 : 0 < G := by linarith
  have w251178 : e * T ≤ 1 := by rwa [le_div_iff₀ w404670] at he1
  set Q := G / e with w880091
  have w202065 : G ≤ Q := by rw [w880091, le_div_iff₀ he]; nlinarith
  have w082438 : T * T ≤ Q := by
    rw [w880091, le_div_iff₀ he]; nlinarith
  have w943554 : 10 ^ 4 ≤ Q := by nlinarith
  have w146387 : 1 ≤ Q := by linarith
  have w307765 : 0 < Q := by linarith
  have w876209 : T ≤ Q := by nlinarith
  have w004806 : 1 ≤ e * Q := by rw [w880091, mul_div_cancel₀ _ he.ne']; linarith
  have w678660 : R' ≤ 10 * Q ^ 2 := by
    have h1 : 10 * T ^ 2 / e ≤ 10 * Q ^ 2 := by
      rw [div_le_iff₀ he]
      have : T ^ 2 ≤ Q * G := by nlinarith
      nlinarith
    linarith
  have hS0 : 0 < S := by rw [hS]; linarith
  have w181020 : S ≤ 13 * Q ^ 2 := by rw [hS]; nlinarith
  have h3 : 1 / e ≤ Q := by rw [div_le_iff₀ he]; linarith
  have hS2 : S ^ 2 ≤ 169 * Q ^ 4 := by nlinarith
  have w962639 : S * (2 * S / e) ≤ 338 * Q ^ 5 := by
    have h2 : S * (2 * S / e) = 2 * S ^ 2 * (1 / e) := by field_simp
    rw [h2]
    have : 0 ≤ 1 / e := by positivity
    have h4 : 2 * S ^ 2 * (1 / e) ≤ 2 * (169 * Q ^ 4) * Q := by gcongr
    nlinarith
  have w772485 : 0 ≤ S * (2 * S / e) := by positivity
  have w543909 : Q ≤ Q ^ 5 := by
    calc Q = Q ^ 1 := (pow_one Q).symm
      _ ≤ Q ^ 5 := pow_le_pow_right₀ w146387 (by norm_num)
  have w981172 : Q ^ 2 ≤ Q ^ 5 := pow_le_pow_right₀ w146387 (by norm_num)
  have hinner : G + c * (N + 1) + c * S * (2 * S / e) ≤ 400 * Q ^ 6 := by
    have w133564 : c * (N + 1) ≤ Q * (Q + 1) := by
      apply mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have w234599 : c * S * (2 * S / e) ≤ Q * (338 * Q ^ 5) := by
      rw [mul_assoc]; exact mul_le_mul (by linarith) w962639 w772485 (by linarith)
    have w911673 : Q * (338 * Q ^ 5) = 338 * Q ^ 6 := by ring
    have w458281 : Q * (Q + 1) = Q ^ 2 + Q := by ring
    have w994151 : Q ^ 2 ≤ Q ^ 6 := pow_le_pow_right₀ w146387 (by norm_num)
    have w801919 : Q ≤ Q ^ 6 := by
      calc Q = Q ^ 1 := (pow_one Q).symm
        _ ≤ Q ^ 6 := pow_le_pow_right₀ w146387 (by norm_num)
    linarith
  have w976737 : 0 ≤ G + c * (N + 1) + c * S * (2 * S / e) := by positivity
  have hnum : d * (G + c * (N + 1) + c * S * (2 * S / e)) ≤ 400 * Q ^ 7 := by
    have := mul_le_mul (show d ≤ Q by linarith) hinner w976737 w307765.le
    have h7 : Q * (400 * Q ^ 6) = 400 * Q ^ 7 := by ring
    linarith
  have hK0 : 0 < K := by rw [hK]; positivity
  have hden : Q ^ 16 / 104 ≤ K * Λ := by
    have w827815 : Q ^ 20 ≤ Λ := hΛ
    have w552198 : 1 / (104 * Q ^ 4) ≤ K := by
      rw [hK, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 1 ≤ e ^ 2 * Q ^ 2 := by
        calc (1 : ℝ) ≤ (e * Q) ^ 2 := one_le_pow₀ w004806
          _ = e ^ 2 * Q ^ 2 := by ring
      linarith only [mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 104 * Q ^ 2 by positivity), w181020]
    calc Q ^ 16 / 104 = 1 / (104 * Q ^ 4) * Q ^ 20 := by field_simp
      _ ≤ K * Λ := mul_le_mul w552198 w827815 (by positivity) hK0.le
  have w256512 : 0 < Q ^ 16 / 104 := by positivity
  have w502249 : d * (G + c * (N + 1) + c * S * (2 * S / e)) / (K * Λ) ≤ 400 * Q ^ 7 / (Q ^ 16 / 104) :=
    div_le_div₀ (by positivity) hnum w256512 hden
  have hfin : 400 * Q ^ 7 / (Q ^ 16 / 104) ≤ 1 / 2 := by
    rw [div_le_iff₀ w256512]
    have w004267 : (10 : ℝ) ^ 36 ≤ Q ^ 9 := by
      calc (10 : ℝ) ^ 36 = (10 ^ 4) ^ 9 := by norm_num
        _ ≤ Q ^ 9 := pow_le_pow_left₀ (by norm_num) w943554 9
    have w306891 : Q ^ 16 = Q ^ 7 * Q ^ 9 := by ring
    rw [w306891]
    have h7 : 0 < Q ^ 7 := by positivity
    have hB : (83200 : ℝ) ≤ Q ^ 9 := le_trans (by norm_num) w004267
    have hm := mul_le_mul_of_nonneg_left hB h7.le
    linarith
  linarith

end w883580.Field.v690086.w144253
