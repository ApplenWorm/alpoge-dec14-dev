module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

noncomputable section
namespace w883580.Field.v690086.w959719

namespace w626514

theorem w923583 {N T G' e' c x : ℝ} (hN : 1 ≤ N) (hT : 100 ≤ T) (w732275 : 1 ≤ G') (he'0 : 0 < e')
    (w415612 : Real.log (G' / e') ≤ T) (w690640 : N ≤ Real.exp T) (hc0 : 0 ≤ c) (hc : c ≤ 16) (hx1 : 1 ≤ x)
    (hx : x ≤ c * N ^ 2 * (G' / e')) : 0 ≤ Real.log x ∧ Real.log x ≤ 4 * T := by
  refine ⟨Real.log_nonneg hx1, ?_⟩
  rw [Real.log_le_iff_le_exp (by linarith)]
  have hE : T + 1 ≤ Real.exp T := Real.add_one_le_exp T
  have w190203 : 0 ≤ G' / e' := div_nonneg (by linarith) he'0.le
  have hq : G' / e' ≤ Real.exp T := (Real.log_le_iff_le_exp (div_pos (by linarith) he'0)).1 w415612
  have hN2 : N ^ 2 ≤ Real.exp T ^ 2 := pow_le_pow_left₀ (by linarith) w690640 2
  have h4 : Real.exp (4 * T) = Real.exp T * Real.exp T ^ 2 * Real.exp T := by
    rw [show 4 * T = T + T + T + T by ring, Real.exp_add, Real.exp_add, Real.exp_add]; ring
  rw [h4]
  calc x ≤ c * N ^ 2 * (G' / e') := hx
    _ ≤ Real.exp T * Real.exp T ^ 2 * Real.exp T :=
      mul_le_mul (mul_le_mul (by linarith) hN2 (by positivity) (by positivity)) hq w190203 (by positivity)

theorem v563462 {w809109 N T G G' : ℝ} (w916902 : 1 ≤ w809109) (hN : 1 ≤ N) (w857782 : 1 ≤ T) (w732275 : 1 ≤ G')
    (hG : (50 * w809109 * N ^ 2 * T) ^ 2 * G' ≤ G) :
    2500 * (N * (w809109 * N ^ 2 * T * G')) ≤ G ∧ 2500 * (w809109 * N ^ 2 * T * G') ≤ G ∧ N ≤ G ∧
      200000 * (w809109 * N ^ 7 * G' * (w809109 * N ^ 2 * T * G')) ≤ G ^ 3 := by
  have w595136 : 0 ≤ N := by linarith
  have w369139 : 0 ≤ G' := by linarith
  have w251034 : 1 ≤ w809109 * T := one_le_mul_of_one_le_of_one_le w916902 w857782
  have hNN : N ≤ N ^ 2 := by nlinarith
  have w626049 : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ hN
  have hP1 : 1 ≤ w809109 * N ^ 2 * T := by
    linarith [mul_nonneg (sub_nonneg.2 w251034) (sub_nonneg.2 w626049)]
  have hPN : N ≤ w809109 * N ^ 2 * T := by linarith [mul_nonneg (sq_nonneg N) (sub_nonneg.2 w251034)]
  have hK1 : 1 ≤ w809109 * N ^ 2 * T * G' := by
    linarith [mul_nonneg (sub_nonneg.2 hP1) (sub_nonneg.2 w732275)]
  have hK0 : 0 ≤ w809109 * N ^ 2 * T * G' := by linarith
  have hGK : 2500 * (w809109 * N ^ 2 * T) * (w809109 * N ^ 2 * T * G') ≤ G := by linarith
  have w933967 : 2500 * (N * (w809109 * N ^ 2 * T * G')) ≤ G := by
    linarith [mul_le_mul_of_nonneg_right hPN hK0]
  have w495959 : N ≤ G := by linarith [mul_le_mul_of_nonneg_left hK1 w595136, mul_nonneg w595136 hK0]
  have w736210 : 0 ≤ G := by linarith
  have w348899 : 0 ≤ 2500 * (w809109 * N ^ 2 * T) * (w809109 * N ^ 2 * T * G') := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ w809109 * N ^ 2 * T) hK0]
  have w966046 : 0 ≤ N ^ 7 * G' * (w809109 * N ^ 2 * T * G') := mul_nonneg (mul_nonneg (pow_nonneg w595136 7) w369139) hK0
  have h1 := mul_le_mul (mul_le_mul hGK hGK w348899 w736210) w495959 w595136 (mul_nonneg w736210 w736210)
  have h2 : w809109 ≤ w809109 ^ 3 * T ^ 3 := by
    have : 1 ≤ w809109 ^ 2 * T ^ 3 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ w916902) (one_le_pow₀ w857782)
    linarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ w809109)]
  have h3 := mul_le_mul_of_nonneg_right h2 w966046
  have h4 : 0 ≤ w809109 ^ 3 * T ^ 3 * (N ^ 7 * G' * (w809109 * N ^ 2 * T * G')) := mul_nonneg (by positivity) w966046
  refine ⟨w933967, by linarith [mul_le_mul_of_nonneg_right hP1 hK0], w495959, ?_⟩
  linarith [h1, h3, h4]

theorem w224399 {d w809109 N T G e Λ G' A H₁ M₂ H₂ : ℝ} (w110546 : 1 ≤ d) (hdc : d ≤ w809109) (hN : 1 ≤ N)
    (hT : 100 ≤ T) (w743664 : T ≤ G) (he : 0 < e) (he1 : e ≤ 1 / T) (hΛ : (G / e) ^ 20 ≤ Λ) (w732275 : 1 ≤ G')
    (hG : (50 * w809109 * N ^ 2 * T) ^ 2 * G' ≤ G) (w671926 : 0 ≤ A) (hA : A ≤ 3 * N * G') (w439348 : 0 ≤ H₁)
    (hH₁ : H₁ ≤ 13 * (w809109 * N ^ 2 * T * G')) (w897046 : 0 ≤ M₂) (hM₂ : M₂ ≤ 8 * N ^ 2 * G') (w580359 : 0 ≤ H₂)
    (hH₂ : H₂ ≤ 45 * N * (w809109 * N ^ 2 * T * G')) :
    d * (8 * A * N ^ 3 * H₁) / (e / (4 * N)) ^ 3 ≤ Λ ∧ d * (8 * M₂ * N ^ 3 * H₂) / (e / 4) ^ 3 ≤ Λ ∧
      2 * M₂ ≤ G ∧ H₂ ≤ G := by
  have w916902 : 1 ≤ w809109 := w110546.trans hdc
  have w857782 : 1 ≤ T := by linarith
  have w595136 : 0 ≤ N := by linarith
  have w369139 : 0 ≤ G' := by linarith
  obtain ⟨w933967, hGK, w495959, w570746⟩ := v563462 w916902 hN w857782 w732275 hG
  have w251034 : 1 ≤ w809109 * T := one_le_mul_of_one_le_of_one_le w916902 w857782
  have hK0 : 0 ≤ w809109 * N ^ 2 * T * G' := by
    linarith [mul_le_mul_of_nonneg_left w251034 (mul_nonneg (sq_nonneg N) w369139), mul_nonneg (sq_nonneg N) w369139]
  have w736210 : 0 ≤ G := by linarith
  have w597482 : 0 ≤ w809109 * N ^ 7 * G' * (w809109 * N ^ 2 * T * G') :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg w595136 7)) w369139) hK0
  have hT' : 1 / T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have w892513 : 1 ≤ G / e := by rw [le_div_iff₀ he]; linarith
  have hfin : ∀ X : ℝ, X ≤ G ^ 3 → X / e ^ 3 ≤ Λ := fun X hX =>
    calc X / e ^ 3 ≤ G ^ 3 / e ^ 3 := div_le_div_of_nonneg_right hX (pow_pos he 3).le
      _ = (G / e) ^ 3 := (div_pow G e 3).symm
      _ ≤ (G / e) ^ 20 := pow_le_pow_right₀ w892513 (by norm_num)
      _ ≤ Λ := hΛ
  have w811216 : 0 ≤ 3 * N * G' := by have := mul_nonneg w595136 w369139; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_pow, div_div_eq_mul_div]
    apply hfin
    have s1 := mul_le_mul hA hH₁ w439348 w811216
    have s2 : 8 * A * N ^ 3 * H₁ ≤ 8 * (3 * N * G') * N ^ 3 * (13 * (w809109 * N ^ 2 * T * G')) := by
      linarith [mul_le_mul_of_nonneg_left s1 (pow_nonneg w595136 3)]
    have s0 : 0 ≤ 8 * A * N ^ 3 * H₁ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) w671926) (pow_nonneg w595136 3)) w439348
    have w624511 := mul_le_mul hdc s2 s0 (by linarith)
    have w886459 := mul_le_mul_of_nonneg_right w624511 (pow_nonneg (by linarith : (0 : ℝ) ≤ 4 * N) 3)
    linarith [w886459, w570746, w597482]
  · rw [div_pow, div_div_eq_mul_div]
    apply hfin
    have w646646 : 0 ≤ 8 * N ^ 2 * G' := by have := mul_nonneg (sq_nonneg N) w369139; linarith
    have s1 := mul_le_mul hM₂ hH₂ w580359 w646646
    have s2 : 8 * M₂ * N ^ 3 * H₂ ≤
        8 * (8 * N ^ 2 * G') * N ^ 3 * (45 * N * (w809109 * N ^ 2 * T * G')) := by
      linarith [mul_le_mul_of_nonneg_left s1 (pow_nonneg w595136 3)]
    have s0 : 0 ≤ 8 * M₂ * N ^ 3 * H₂ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) w897046) (pow_nonneg w595136 3)) w580359
    have w624511 := mul_le_mul hdc s2 s0 (by linarith)
    have w886459 := mul_le_mul_of_nonneg_right w624511 (by norm_num : (0 : ℝ) ≤ 4 ^ 3)
    have w710631 : 0 ≤ w809109 * N ^ 6 * G' * (w809109 * N ^ 2 * T * G') := by
      have := mul_nonneg (mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ w809109) (pow_nonneg w595136 6)) w369139) hK0
      linarith
    have w911673 := mul_le_mul_of_nonneg_left hN w710631
    linarith [w886459, w570746, w597482, w911673]
  · linarith [mul_le_mul_of_nonneg_left w251034 (mul_nonneg (sq_nonneg N) w369139)]
  · linarith [mul_nonneg w595136 hK0]

theorem w580392 {d w809109 N T G' L₁ L₂ : ℝ} (w110546 : 1 ≤ d) (hdc : d ≤ w809109) (hN : 1 ≤ N) (hT : 100 ≤ T)
    (w732275 : 1 ≤ G') (w984677 : 0 ≤ L₁) (h1b : L₁ ≤ 4 * T) (w536068 : 0 ≤ L₂) (h2b : L₂ ≤ 4 * T) :
    0 ≤ N * (G' + 2) ∧ N * (G' + 2) ≤ 3 * N * G' ∧
    0 ≤ N * G' + w809109 * N * (N * (G' + 2)) * L₁ ∧
    N * G' + w809109 * N * (N * (G' + 2)) * L₁ ≤ 13 * (w809109 * N ^ 2 * T * G') ∧
    0 ≤ N * (2 * (N * (G' + 2)) + 2) ∧ N * (2 * (N * (G' + 2)) + 2) ≤ 8 * N ^ 2 * G' ∧
    0 ≤ N * (N * G' + w809109 * N * (N * (G' + 2)) * L₁) + w809109 * N * (N * (2 * (N * (G' + 2)) + 2)) * L₂ ∧
    N * (N * G' + w809109 * N * (N * (G' + 2)) * L₁) + w809109 * N * (N * (2 * (N * (G' + 2)) + 2)) * L₂ ≤
      45 * N * (w809109 * N ^ 2 * T * G') := by
  have w595136 : 0 ≤ N := by linarith
  have w369139 : 0 ≤ G' := by linarith
  have w916902 : 0 ≤ w809109 := by linarith
  have w133564 : 0 ≤ w809109 * N := mul_nonneg w916902 w595136
  have w811216 : 0 ≤ N * G' := mul_nonneg w595136 w369139
  have hNN : N ≤ N ^ 2 := by linarith [mul_le_mul_of_nonneg_left hN w595136]
  have w123465 : N ^ 2 ≤ N ^ 2 * G' := by linarith [mul_le_mul_of_nonneg_left w732275 (sq_nonneg N)]
  have w806460 : 0 ≤ N ^ 2 * G' := mul_nonneg (sq_nonneg N) w369139
  have w251034 : 1 ≤ w809109 * T := one_le_mul_of_one_le_of_one_le (w110546.trans hdc) (by linarith)
  have hK : N ^ 2 * G' ≤ w809109 * N ^ 2 * T * G' := by
    linarith [mul_le_mul_of_nonneg_left w251034 w806460]
  have w671926 : 0 ≤ N * (G' + 2) := by linarith
  have hA : N * (G' + 2) ≤ 3 * N * G' := by linarith [mul_le_mul_of_nonneg_left w732275 w595136]
  have hI0 : 0 ≤ w809109 * N * (N * (G' + 2)) * L₁ := mul_nonneg (mul_nonneg w133564 w671926) w984677
  have w439348 : 0 ≤ N * G' + w809109 * N * (N * (G' + 2)) * L₁ := by linarith
  have hH₁ : N * G' + w809109 * N * (N * (G' + 2)) * L₁ ≤ 13 * (w809109 * N ^ 2 * T * G') := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hA w133564) h1b w984677
      (by linarith [mul_nonneg w133564 w811216])
    linarith [mul_le_mul_of_nonneg_right hNN w369139]
  have w897046 : 0 ≤ N * (2 * (N * (G' + 2)) + 2) := by linarith [sq_nonneg N]
  have hM₂ : N * (2 * (N * (G' + 2)) + 2) ≤ 8 * N ^ 2 * G' := by linarith
  have w121756 : 0 ≤ w809109 * N * (N * (2 * (N * (G' + 2)) + 2)) * L₂ := mul_nonneg (mul_nonneg w133564 w897046) w536068
  refine ⟨w671926, hA, w439348, hH₁, w897046, hM₂, by linarith [mul_nonneg w595136 w439348], ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hH₁ w595136
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hM₂ w133564) h2b w536068 (by linarith [mul_nonneg w133564 w806460])
  linarith

end w626514

theorem w718940 {d w809109 N T G e Λ G' e' : ℝ} (w110546 : 1 ≤ d) (hdc : d ≤ w809109) (hN : 1 ≤ N) (hT : 100 ≤ T)
    (w743664 : T ≤ G) (he : 0 < e) (he1 : e ≤ 1 / T) (hΛ : (G / e) ^ 20 ≤ Λ) (w732275 : 1 ≤ G') (he'0 : 0 < e')
    (w083123 : e' ≤ 1) (w415612 : Real.log (G' / e') ≤ T) (w690640 : N ≤ Real.exp T)
    (hG : (50 * w809109 * N ^ 2 * T) ^ 2 * G' ≤ G) :
    0 ≤ N * G' + w809109 * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N)) ∧
    d * (8 * (N * (G' + 2)) * N ^ 3 *
        (N * G' + w809109 * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N)))) /
      (e / (4 * N)) ^ 3 ≤ Λ ∧
    d * (8 * (N * (2 * (N * (G' + 2)) + 2)) * N ^ 3 *
        (N * (N * G' + w809109 * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N))) +
          w809109 * N * (N * (2 * (N * (G' + 2)) + 2)) * Real.log (2 * (N * (2 * (N * (G' + 2)) + 2)) / e'))) /
      (e / 4) ^ 3 ≤ Λ ∧
    2 * (N * (2 * (N * (G' + 2)) + 2)) ≤ G ∧
    N * (N * G' + w809109 * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N))) +
        w809109 * N * (N * (2 * (N * (G' + 2)) + 2)) * Real.log (2 * (N * (2 * (N * (G' + 2)) + 2)) / e') ≤ G := by
  have w595136 : 0 ≤ N := by linarith
  have w369139 : 0 ≤ G' := by linarith
  have hNN : N ≤ N ^ 2 := by linarith [mul_le_mul_of_nonneg_left hN w595136]
  have w626049 : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ hN
  have w123465 : N ^ 2 ≤ N ^ 2 * G' := by linarith [mul_le_mul_of_nonneg_left w732275 (sq_nonneg N)]
  have w806460 : 0 ≤ N ^ 2 * G' := mul_nonneg (sq_nonneg N) w369139
  have w559078 : 1 ≤ 2 * (N * (G' + 2)) / (e' / N) := by
    rw [div_div_eq_mul_div, le_div_iff₀ he'0]; linarith
  have w290878 : 2 * (N * (G' + 2)) / (e' / N) ≤ 6 * N ^ 2 * (G' / e') := by
    rw [div_div_eq_mul_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) he'0.le
  have w156153 : 1 ≤ 2 * (N * (2 * (N * (G' + 2)) + 2)) / e' := by
    rw [le_div_iff₀ he'0]; linarith
  have w825333 : 2 * (N * (2 * (N * (G' + 2)) + 2)) / e' ≤ 16 * N ^ 2 * (G' / e') := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) he'0.le
  obtain ⟨w984677, h1b⟩ := w626514.w923583 hN hT w732275 he'0 w415612 w690640 (by norm_num : (0 : ℝ) ≤ 6)
    (by norm_num) w559078 w290878
  obtain ⟨w536068, h2b⟩ := w626514.w923583 hN hT w732275 he'0 w415612 w690640 (by norm_num : (0 : ℝ) ≤ 16)
    (by norm_num) w156153 w825333
  generalize Real.log (2 * (N * (G' + 2)) / (e' / N)) = L₁ at w984677 h1b ⊢
  generalize Real.log (2 * (N * (2 * (N * (G' + 2)) + 2)) / e') = L₂ at w536068 h2b ⊢
  obtain ⟨w671926, hA, w439348, hH₁, w897046, hM₂, w580359, hH₂⟩ := w626514.w580392 w110546 hdc hN hT w732275 w984677 h1b w536068 h2b
  exact ⟨w439348, w626514.w224399 w110546 hdc hN hT w743664 he he1 hΛ w732275 hG w671926 hA w439348 hH₁ w897046 hM₂ w580359 hH₂⟩

end w883580.Field.v690086.w959719
