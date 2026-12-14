module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace w920300.v307400.w335201

theorem w696615 {o T G σ' k w492462 NF S K Λ w830506 w922166 w279730 sh : ℝ} (c₁ c : ℕ)
    (hT : 100 ≤ T) (w743664 : T ≤ G) (hσ : 1 ≤ σ') (w532320 : 0 ≤ k) (w602379 : k ≤ T) (ho : o = (T ^ (c₁ + 10))⁻¹)
    (w835017 : 0 ≤ w492462) (w181890 : w492462 ≤ T * G ^ 7) (w751453 : 0 ≤ NF) (hNF : NF ≤ k * (σ' * T + σ' + 4))
    (hS : S = w492462 + NF + G ^ 4 + 2) (hK : K = o ^ 2 / (8 * S + 4 * w492462 + 1))
    (w897747 : 0 ≤ w830506) (w881833 : w830506 ≤ k * (σ' * G ^ 20))
    (w180367 : w922166 = 2 * w492462 * (w830506 + 2000 * w492462 ^ 2 * (T ^ 2 + Real.log (2 * w492462))))
    (hfH : w279730 = w830506 + w492462 ^ 2 * T ^ 2 + 2000 * w492462 ^ 2 * (T ^ 2 + Real.log (2 * w492462)))
    (hc : 3 * c₁ + 100 ≤ c) (hΛ : (σ' * G * T) ^ c ≤ Λ)
    (w800729 : sh ≤ (T ^ (c₁ + 10))⁻¹ + (T + 1) ^ 2 * (1 + T) / Λ) :
    sh + w922166 / (K * Λ) + (w279730 + G ^ 20 + 2000 * S * (2 * S / o)) / (K * Λ) < 1 := by
  have w404670 : 0 < T := by linarith
  have w736210 : 0 < G := by linarith
  have w417284 : 1 ≤ G := by linarith
  have w732630 : 0 < σ' := by linarith
  set P : ℝ := T ^ (c₁ + 10) with w481624
  have w246785 : T ≤ P := le_self_pow₀ (by linarith) (by omega)
  have hP0 : 0 < P := by linarith
  have w912953 : ∀ a b : ℕ, a ≤ b → G ^ a ≤ G ^ b := fun a b h => pow_le_pow_right₀ w417284 h
  have w914767 : ∀ a : ℕ, 0 < G ^ a := fun a => pow_pos w736210 a
  have w174783 : ∀ a : ℕ, G ^ a ≤ σ' * G ^ a := fun a => le_mul_of_one_le_left (w914767 a).le hσ
  have w009056 : k ≤ G := w602379.trans w743664
  have w093538 : 1 ≤ G ^ 8 := one_le_pow₀ w417284
  have w105528 : w492462 ≤ G ^ 8 := by
    calc w492462 ≤ T * G ^ 7 := w181890
      _ ≤ G * G ^ 7 := mul_le_mul_of_nonneg_right w743664 (w914767 7).le
      _ = G ^ 8 := by ring
  have w712724 : NF ≤ 6 * σ' * G ^ 2 := by
    have a1 : σ' * T ≤ σ' * G := mul_le_mul_of_nonneg_left w743664 w732630.le
    have a2 : σ' ≤ σ' * G := le_mul_of_one_le_right w732630.le w417284
    have a3 : 1 ≤ σ' * G := one_le_mul_of_one_le_of_one_le hσ w417284
    have w660186 : σ' * T + σ' + 4 ≤ 6 * σ' * G := by linarith
    calc NF ≤ k * (σ' * T + σ' + 4) := hNF
      _ ≤ G * (6 * σ' * G) := mul_le_mul w009056 w660186 (by positivity) w736210.le
      _ = 6 * σ' * G ^ 2 := by ring
  have w496678 : S ≤ 10 * σ' * G ^ 8 := by
    have h1 := w912953 2 8 (by norm_num)
    have h2 := w912953 4 8 (by norm_num)
    have h4 : σ' * G ^ 2 ≤ σ' * G ^ 8 := mul_le_mul_of_nonneg_left h1 w732630.le
    have h5 := w174783 8
    rw [hS]
    linarith
  have hS2 : 2 ≤ S := by
    have := (w914767 4).le
    rw [hS]
    linarith
  set den : ℝ := 8 * S + 4 * w492462 + 1 with w664369
  have w567160 : 0 < den := by linarith
  have hden : den ≤ 85 * σ' * G ^ 8 := by
    have h5 := w174783 8
    linarith
  have w637485 : w830506 ≤ σ' * G ^ 21 := by
    calc w830506 ≤ k * (σ' * G ^ 20) := w881833
      _ ≤ G * (σ' * G ^ 20) := mul_le_mul_of_nonneg_right w009056 (by positivity)
      _ = σ' * G ^ 21 := by ring
  have w463900 : Real.log (2 * w492462) ≤ 2 * G ^ 8 := (Real.log_le_self (by positivity)).trans (by linarith)
  have w944431 : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ w404670.le w743664 2
  have hL : T ^ 2 + Real.log (2 * w492462) ≤ 3 * G ^ 8 := by
    have := w912953 2 8 (by norm_num)
    linarith
  have w040538 : w492462 ^ 2 ≤ G ^ 16 := by
    calc w492462 ^ 2 ≤ (G ^ 8) ^ 2 := pow_le_pow_left₀ w835017 w105528 2
      _ = G ^ 16 := by ring
  have hW : 2000 * w492462 ^ 2 * (T ^ 2 + Real.log (2 * w492462)) ≤ 6000 * G ^ 24 := by
    calc 2000 * w492462 ^ 2 * (T ^ 2 + Real.log (2 * w492462)) ≤ 2000 * w492462 ^ 2 * (3 * G ^ 8) :=
          mul_le_mul_of_nonneg_left hL (by positivity)
      _ ≤ 2000 * G ^ 16 * (3 * G ^ 8) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w040538 (by norm_num)) (by positivity)
      _ = 6000 * G ^ 24 := by ring
  have w970960 : σ' * G ^ 21 ≤ σ' * G ^ 24 := mul_le_mul_of_nonneg_left (w912953 21 24 (by norm_num)) w732630.le
  have w777271 := w174783 24
  have w755539 : w922166 ≤ 12002 * σ' * G ^ 32 := by
    rw [w180367]
    have hY : w830506 + 2000 * w492462 ^ 2 * (T ^ 2 + Real.log (2 * w492462)) ≤ 6001 * σ' * G ^ 24 := by linarith
    calc 2 * w492462 * (w830506 + 2000 * w492462 ^ 2 * (T ^ 2 + Real.log (2 * w492462))) ≤ 2 * w492462 * (6001 * σ' * G ^ 24) :=
          mul_le_mul_of_nonneg_left hY (by positivity)
      _ ≤ 2 * G ^ 8 * (6001 * σ' * G ^ 24) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 12002 * σ' * G ^ 32 := by ring
  have w389366 : w279730 ≤ 6002 * σ' * G ^ 24 := by
    rw [hfH]
    have h1 : w492462 ^ 2 * T ^ 2 ≤ G ^ 16 * G ^ 2 := mul_le_mul w040538 w944431 (by positivity) (by positivity)
    have h2 : G ^ 16 * G ^ 2 ≤ σ' * G ^ 24 := by
      calc G ^ 16 * G ^ 2 = G ^ 18 := by ring
        _ ≤ G ^ 24 := w912953 18 24 (by norm_num)
        _ ≤ σ' * G ^ 24 := w777271
    linarith
  have w943554 : 2000 * S * (2 * S / o) = 4000 * S ^ 2 * P := by
    rw [ho, div_inv_eq_mul]; ring
  have w027298 : S ^ 2 ≤ 100 * σ' ^ 2 * G ^ 16 := by
    calc S ^ 2 ≤ (10 * σ' * G ^ 8) ^ 2 := pow_le_pow_left₀ (by linarith) w496678 2
      _ = 100 * σ' ^ 2 * G ^ 16 := by ring
  have w063690 : 4000 * S ^ 2 * P ≤ 400000 * (σ' ^ 2 * G ^ 16 * P) := by
    have : 4000 * S ^ 2 ≤ 400000 * (σ' ^ 2 * G ^ 16) := by linarith
    calc 4000 * S ^ 2 * P ≤ 400000 * (σ' ^ 2 * G ^ 16) * P := mul_le_mul_of_nonneg_right this hP0.le
      _ = 400000 * (σ' ^ 2 * G ^ 16 * P) := by ring
  set Z : ℝ := σ' ^ 2 * G ^ 32 * P with w634240
  have w019127 : 0 ≤ Z := by positivity
  have w466155 : σ' ≤ σ' ^ 2 := by nlinarith
  have w617143 : σ' * G ^ 32 ≤ Z := by
    calc σ' * G ^ 32 ≤ σ' ^ 2 * G ^ 32 := mul_le_mul_of_nonneg_right w466155 (w914767 32).le
      _ ≤ σ' ^ 2 * G ^ 32 * P := le_mul_of_one_le_right (by positivity) (by linarith)
  have w020316 : σ' * G ^ 24 ≤ σ' * G ^ 32 := mul_le_mul_of_nonneg_left (w912953 24 32 (by norm_num)) w732630.le
  have w209388 : G ^ 20 ≤ σ' * G ^ 32 := (w912953 20 32 (by norm_num)).trans (w174783 32)
  have w574720 : σ' ^ 2 * G ^ 16 * P ≤ Z :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (w912953 16 32 (by norm_num)) (by positivity)) hP0.le
  have w821411 : w922166 + (w279730 + G ^ 20 + 2000 * S * (2 * S / o)) ≤ 500000 * Z := by
    rw [w943554]
    linarith
  have w184674 : 10 ^ 12 * (σ' ^ 3 * G ^ 40 * P ^ 3) ≤ Λ := by
    have hb1 : 1 ≤ σ' * G * T :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hσ w417284) (by linarith)
    have h1 : (σ' * G * T) ^ (3 * c₁ + 100) ≤ Λ := le_trans (pow_le_pow_right₀ hb1 hc) hΛ
    rw [mul_pow, mul_pow] at h1
    have e1 : σ' ^ 3 ≤ σ' ^ (3 * c₁ + 100) := pow_le_pow_right₀ hσ (by omega)
    have e2 : G ^ 40 ≤ G ^ (3 * c₁ + 100) := w912953 _ _ (by omega)
    have w694113 : 10 ^ 12 * P ^ 3 ≤ T ^ (3 * c₁ + 100) := by
      have e : T ^ (3 * c₁ + 100) = T ^ 70 * P ^ 3 := by
        rw [w481624, ← pow_mul, ← pow_add]
        congr 1
        ring
      rw [e]
      have w852979 : (10 : ℝ) ^ 12 ≤ T ^ 70 :=
        calc (10 : ℝ) ^ 12 ≤ 100 ^ 70 := by norm_num
          _ ≤ T ^ 70 := pow_le_pow_left₀ (by norm_num) hT 70
      exact mul_le_mul_of_nonneg_right w852979 (by positivity)
    calc 10 ^ 12 * (σ' ^ 3 * G ^ 40 * P ^ 3) = σ' ^ 3 * G ^ 40 * (10 ^ 12 * P ^ 3) := by ring
      _ ≤ σ' ^ (3 * c₁ + 100) * G ^ (3 * c₁ + 100) * T ^ (3 * c₁ + 100) :=
          mul_le_mul (mul_le_mul e1 e2 (by positivity) (by positivity)) w694113 (by positivity) (by positivity)
      _ ≤ Λ := h1
  have w966046 : 0 ≤ σ' ^ 3 * G ^ 40 * P ^ 3 := by positivity
  have w437587 : 0 < Λ := lt_of_lt_of_le (by positivity) w184674
  have w592256 : w922166 / (K * Λ) + (w279730 + G ^ 20 + 2000 * S * (2 * S / o)) / (K * Λ) ≤ 1 / 100 := by
    rw [← add_div]
    have w007448 : K * Λ = Λ / (den * P ^ 2) := by
      rw [hK, ho]
      field_simp
    rw [w007448, div_div_eq_mul_div, div_le_iff₀ w437587]
    calc (w922166 + (w279730 + G ^ 20 + 2000 * S * (2 * S / o))) * (den * P ^ 2)
        ≤ (500000 * Z) * (den * P ^ 2) := mul_le_mul_of_nonneg_right w821411 (by positivity)
      _ ≤ (500000 * Z) * (85 * σ' * G ^ 8 * P ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hden (by positivity)) (by positivity)
      _ = 42500000 * (σ' ^ 3 * G ^ 40 * P ^ 3) := by rw [w634240]; ring
      _ ≤ 1 / 100 * Λ := by linarith
  have w831995 : sh ≤ 1 / 50 := by
    have h1 : P⁻¹ ≤ 1 / 100 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : (T + 1) ^ 2 * (1 + T) / Λ ≤ 1 / 100 := by
      rw [div_le_iff₀ w437587]
      have h3 : (T + 1) ^ 2 * (1 + T) ≤ 8 * T ^ 3 := by
        have h4 : (T + 1) ^ 3 ≤ (2 * T) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
        calc (T + 1) ^ 2 * (1 + T) = (T + 1) ^ 3 := by ring
          _ ≤ (2 * T) ^ 3 := h4
          _ = 8 * T ^ 3 := by ring
      have h5 : T ^ 3 ≤ σ' ^ 3 * G ^ 40 * P ^ 3 := by
        calc T ^ 3 ≤ P ^ 3 := pow_le_pow_left₀ w404670.le w246785 3
          _ ≤ σ' ^ 3 * G ^ 40 * P ^ 3 :=
            le_mul_of_one_le_left (by positivity)
              (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hσ) (one_le_pow₀ w417284))
      linarith
    linarith
  linarith

end w920300.v307400.w335201
