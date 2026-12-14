module
public import P.M67883

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w057328.w251110
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w499400 {T T₂ e₁ e₂ G₁ G₂ w809109 : ℝ} {c₂ d N : ℕ} (hT : 100 ≤ T) (hT₂ : T₂ = T ^ 30)
    (he₁ : e₁ = (T₂ ^ (c₂ + 10))⁻¹) (he₂ : e₂ = (T₂ ^ c₂)⁻¹) (w319859 : e₂ ≤ 1 / T₂) (hN : (N : ℝ) ≤ T ^ 5)
    (hd : (d : ℝ) ≤ T) (w916902 : w809109 ^ 10 ≤ T) (hG₁ : 0 ≤ G₁) (hG : T₂ ^ 3 * G₁ ≤ G₂) :
    (N : ℝ) * e₁ + e₂ / 2 ≤ 1 / 10 ∧ 3600 * (N : ℝ) * e₁ ≤ e₂ ∧ (N : ℝ) ≤ Real.exp T₂ ∧
      (50 * w809109 * (N : ℝ) ^ 2 * T₂) ^ 2 * G₁ ≤ G₂ ∧ (T₂ ^ 5)⁻¹ ≤ 1 ∧
      1000 * (d : ℝ) ^ 2 * e₁ * T₂ ^ 2 ≤ (T₂ ^ 5)⁻¹ ∧ w809109 ≤ T₂ := by
  have w857782 : (1:ℝ) ≤ T := by linarith
  have w528464 : (1:ℝ) ≤ T₂ := by rw [hT₂]; exact one_le_pow₀ w857782
  have w695500 : (0:ℝ) < T₂ := by linarith
  have w783707 : T ^ 23 ≤ T₂ := by rw [hT₂]; exact pow_le_pow_right₀ w857782 (by norm_num)
  have w798747 : T ^ 5 ≤ T ^ 23 := pow_le_pow_right₀ w857782 (by norm_num)
  have w944431 : T ^ 2 ≤ T ^ 23 := pow_le_pow_right₀ w857782 (by norm_num)
  have w216720 : T ^ 4 ≤ T ^ 23 := pow_le_pow_right₀ w857782 (by norm_num)
  have w561615 : (10000:ℝ) ≤ T ^ 2 := by nlinarith
  have w581186 : (10000:ℝ) ≤ T₂ := by linarith
  have w595136 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have w579870 : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have w690640 : (N:ℝ) ≤ T₂ := hN.trans (w798747.trans w783707)
  have w370146 : 0 ≤ e₂ := by rw [he₂]; positivity
  have w446405 : 0 ≤ e₁ := by rw [he₁]; positivity
  have w272506 : (0:ℝ) < T₂ ^ 10 := by positivity
  have w681563 : e₁ = e₂ * (T₂ ^ 10)⁻¹ := by rw [he₁, he₂, pow_add, mul_inv]
  have w824608 : T₂ ^ 2 ≤ T₂ ^ 10 := pow_le_pow_right₀ w528464 (by norm_num)
  have w593734 : 3600 * (N:ℝ) ≤ T₂ ^ 10 := by
    have h1 : 3600 * (N:ℝ) ≤ T₂ * T₂ := mul_le_mul (by linarith) w690640 w595136 w695500.le
    have h2 : T₂ * T₂ = T₂ ^ 2 := by ring
    linarith
  have g2 : 3600 * (N:ℝ) * e₁ ≤ e₂ := by
    have h := (div_le_one w272506).2 w593734
    calc 3600 * (N:ℝ) * e₁ = (3600 * (N:ℝ) / T₂ ^ 10) * e₂ := by rw [w681563]; ring
      _ ≤ 1 * e₂ := mul_le_mul_of_nonneg_right h w370146
      _ = e₂ := one_mul _
  have w436562 : e₂ ≤ 1 / 100 := w319859.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hNe : 0 ≤ (N:ℝ) * e₁ := mul_nonneg w595136 w446405
  have w972280 : 3600 * ((N:ℝ) * e₁) ≤ e₂ := by rw [← mul_assoc]; exact g2
  have w078799 : w809109 ^ 2 ≤ T := by
    rcases le_total (w809109 ^ 2) 1 with h | h
    · linarith
    · calc w809109 ^ 2 ≤ (w809109 ^ 2) ^ 5 := le_self_pow₀ h (by norm_num)
        _ = w809109 ^ 10 := by ring
        _ ≤ T := w916902
  have w880662 : (N:ℝ) ^ 4 ≤ (T ^ 5) ^ 4 := pow_le_pow_left₀ w595136 hN 4
  have w619423 : 2500 * w809109 ^ 2 * (N:ℝ) ^ 4 ≤ T₂ := by
    have h1 : 2500 * w809109 ^ 2 ≤ T ^ 2 * T := mul_le_mul (by linarith) w078799 (sq_nonneg _) (by positivity)
    have h2 : 2500 * w809109 ^ 2 * (N:ℝ) ^ 4 ≤ T ^ 2 * T * (T ^ 5) ^ 4 :=
      mul_le_mul h1 w880662 (by positivity) (by positivity)
    have h3 : T ^ 2 * T * (T ^ 5) ^ 4 = T ^ 23 := by ring
    linarith
  have w469865 : (d:ℝ) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ w579870 hd 2
  have w850987 : 1000 * (d:ℝ) ^ 2 ≤ T₂ ^ 3 := by
    have h1 : 1000 * (d:ℝ) ^ 2 ≤ T ^ 2 * T ^ 2 := mul_le_mul (by linarith) w469865 (by positivity) (by positivity)
    have h2 : T ^ 2 * T ^ 2 = T ^ 4 := by ring
    have h3 : T₂ ≤ T₂ ^ 3 := by
      calc T₂ = T₂ ^ 1 := (pow_one _).symm
        _ ≤ T₂ ^ 3 := pow_le_pow_right₀ w528464 (by norm_num)
    linarith
  have w604617 : e₁ ≤ (T₂ ^ 10)⁻¹ := by
    rw [he₁]; exact inv_anti₀ w272506 (pow_le_pow_right₀ w528464 (by omega))
  refine ⟨by linarith, g2, by linarith [Real.add_one_le_exp T₂], ?_, ?_, ?_, ?_⟩
  · calc (50 * w809109 * (N:ℝ) ^ 2 * T₂) ^ 2 * G₁ = (2500 * w809109 ^ 2 * (N:ℝ) ^ 4) * (T₂ ^ 2 * G₁) := by ring
      _ ≤ T₂ * (T₂ ^ 2 * G₁) := mul_le_mul_of_nonneg_right w619423 (by positivity)
      _ = T₂ ^ 3 * G₁ := by ring
      _ ≤ G₂ := hG
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ w528464)
  · have step : 1000 * (d:ℝ) ^ 2 * e₁ ≤ T₂ ^ 3 * (T₂ ^ 10)⁻¹ :=
      mul_le_mul w850987 w604617 w446405 (by positivity)
    have heq : T₂ ^ 3 * (T₂ ^ 10)⁻¹ * T₂ ^ 2 = (T₂ ^ 5)⁻¹ := by
      field_simp
    calc 1000 * (d:ℝ) ^ 2 * e₁ * T₂ ^ 2 ≤ T₂ ^ 3 * (T₂ ^ 10)⁻¹ * T₂ ^ 2 :=
          mul_le_mul_of_nonneg_right step (by positivity)
      _ = (T₂ ^ 5)⁻¹ := heq
  · rcases le_total w809109 1 with h | h
    · linarith
    · nlinarith

end w883580.Field.v690086.w993584.w057328.w251110
