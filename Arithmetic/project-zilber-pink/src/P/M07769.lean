module
public import P.M74610
public import P.M10891
public import P.M24890
public import P.M98102
public import P.M42796
public import P.M87564
public import P.M05796
public import P.M25131
public import P.M51302
public import P.M12300
public import P.M03228
public import P.M88122
public import P.M05780

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w904492 w883580.Field
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w876526 {X Λ N : ℝ} (hX : 300 ≤ X) (hΛ : X ^ 10 ≤ Λ) (hN : N ≤ 20000 * X ^ 6) :
    N / (1 / (8 * X) * Λ) ≤ 1 / 8 := by
  have w966046 : 0 < X := by linarith
  have h3 : (300 : ℝ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (by norm_num) hX 3
  have w394813 : 0 ≤ X ^ 7 := by positivity
  have key : 1280000 * X ^ 7 ≤ Λ := by
    have w977972 : (1280000 : ℝ) ≤ X ^ 3 := le_trans (by norm_num) h3
    calc 1280000 * X ^ 7 ≤ X ^ 3 * X ^ 7 := mul_le_mul_of_nonneg_right w977972 w394813
      _ = X ^ 10 := by ring
      _ ≤ Λ := hΛ
  have w437587 : 0 < Λ := lt_of_lt_of_le (by positivity) key
  rw [div_le_iff₀ (by positivity)]
  have e : 1 / 8 * (1 / (8 * X) * Λ) = Λ / (64 * X) := by field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  have h1 : N * (64 * X) ≤ 20000 * X ^ 6 * (64 * X) := mul_le_mul_of_nonneg_right hN (by positivity)
  have e2 : 20000 * X ^ 6 * (64 * X) = 1280000 * X ^ 7 := by ring
  linarith only [h1, e2, key]

theorem w924101 (a : ℤ) (i i' : Fin 2) :
    NumberField.house (((w025540 ((a : ℤ) : 𝓞 L)) i i' : 𝓞 L) : L) ≤ |(a : ℝ)| + 1 := by
  have h0 := NumberField.house_intCast (K := L) 0
  have h1 := NumberField.house_intCast (K := L) 1
  have ha := NumberField.house_intCast (K := L) (-a)
  simp only [Int.cast_zero, abs_zero, Int.cast_one, abs_one, Int.cast_neg, abs_neg] at h0 h1 ha
  have hab := abs_nonneg (a : ℝ)
  fin_cases i <;> fin_cases i' <;> simp [w025540, h0, h1, ha] <;> linarith

theorem w100199 (a a' : ℤ) :
    w025540 ((a : ℤ) : 𝓞 L) 0 0 * w025540 ((a' : ℤ) : 𝓞 L) 0 1 - w025540 ((a : ℤ) : 𝓞 L) 0 1 * w025540 ((a' : ℤ) : 𝓞 L) 0 0 =
      (((a - a' : ℤ)) : 𝓞 L) := by
  simp [w025540]
  ring

theorem w969321 {k R B T r : ℝ} (hk : 3 ≤ k) (hR : 0 ≤ R) (hB : 0 ≤ B) (hT : 1 ≤ T) (hrR : r ≤ R) :
    300 ≤ (k + 2) * (R + B + T + 100) ∧ k + T + R + B + 1 ≤ (k + 2) * (R + B + T + 100) ∧
      k * B ≤ (k + 2) * (R + B + T + 100) ∧ k * r ≤ (k + 2) * (R + B + T + 100) ∧
      2 * R + 1 ≤ (k + 2) * (R + B + T + 100) := by
  have h1 : 0 ≤ (k + 2) * (R + B + T + 100) - (k + 2) * 100 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_, by nlinarith⟩
  have : k * r ≤ k * R := mul_le_mul_of_nonneg_left hrR (by linarith)
  nlinarith

theorem w793166 {d a : ℝ} (h : d ^ 2 ≤ a) (ha : a ≤ 1 / 2) (h0 : 0 ≤ d) : d ≤ 1 := by
  nlinarith

theorem w611336 {Hn k w283858 : ℕ} {T R B w421579 : ℝ} (w740734 : (0 : ℝ) < Hn) (w942730 : (0 : ℝ) < k) (w871604 : 0 < w421579)
    (w834194 : Real.log Hn ≤ T) (w223526 : (w283858 : ℝ) ≤ R) (w745081 : (k : ℝ) + T + R + B + 1 ≤ w421579) (hB0 : 0 ≤ B)
    (w079252 : (k : ℝ) * w283858 ≤ w421579) (w578897 : (1 : ℝ) ≤ k) (w221876 : 0 ≤ R) :
    Real.log (2 * Hn * k * w283858) ≤ w421579 ∧ Real.log (2 * Hn * ((k : ℝ) * w283858 + 1)) ≤ 2 * w421579 := by
  have w079641 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith only [this]
  have hL : Real.log (2 * Hn * k * w283858) ≤ w421579 := by
    rcases Nat.eq_zero_or_pos w283858 with h0 | hpos
    · rw [h0]
      simp only [Nat.cast_zero, mul_zero, Real.log_zero]
      exact w871604.le
    · have w631676 : (1 : ℝ) ≤ w283858 := by exact_mod_cast hpos
      rw [Real.log_mul (mul_pos (mul_pos      two_pos w740734) w942730).ne' (lt_of_lt_of_le one_pos w631676).ne',
        Real.log_mul (mul_pos two_pos         w740734).ne' w942730.ne', Real.log_mul two_ne_zero w740734.ne']
      have w265582 := Real.log_le_sub_one_of_pos w942730
      have w797567 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos w631676)
      linarith only [w079641, w265582, w797567, w834194, w223526, w745081, hB0]
  have hL2 : Real.log (2 * Hn * ((k : ℝ) * w283858 + 1)) ≤ 2 * w421579 := by
    have hp1 : (0 : ℝ) < (k : ℝ) * w283858 + 1 := by positivity
    rw [Real.log_mul (mul_pos two_pos w740734).ne' hp1.ne', Real.log_mul two_ne_zero w740734.ne']
    have w166225 := Real.log_le_sub_one_of_pos hp1
    linarith only [w079641, w166225, w834194, w079252, w745081, w578897, w221876, hB0]
  exact ⟨hL, hL2⟩

theorem w723137 {D c B w421579 K Λ k T R : ℝ} (hK : K = 1 / (8 * w421579)) (w215012 : 300 ≤ w421579) (hΛ : w421579 ^ 10 ≤ Λ)
    (w596815 : c ≤ w421579) (w745081 : k + T + R + B + 1 ≤ w421579) (w578897 : 1 ≤ k) (w221876 : 0 ≤ R) (w404670 : 0 ≤ T) (hS1 : 1 ≤ w421579)
    (w578794 : w421579 ≤ w421579 ^ 4) (w214987 : 0 ≤ D) (w154208 : D ≤ w421579) (w871604 : 0 < w421579) :
    D * (B + 4 * w421579 ^ 4 + c * w421579 * (2 * w421579 / (1 / 4))) / (K * Λ) ≤ 1 / 8 := by
  rw [hK]
  refine w876526 w215012 hΛ ?_
  have e : c * w421579 * (2 * w421579 / (1 / 4)) = c * (8 * w421579 ^ 2) := by ring
  have w376869 : c * (8 * w421579 ^ 2) ≤ w421579 * (8 * w421579 ^ 2) := mul_le_mul_of_nonneg_right w596815 (by positivity)
  have w887958 : B ≤ w421579 := by linarith only [w745081, w578897, w221876, w404670]
  have w341115 : w421579 ^ 3 ≤ w421579 ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
  have w694113 : w421579 * (8 * w421579 ^ 2) = 8 * w421579 ^ 3 := by ring
  have w660186 : B + 4 * w421579 ^ 4 + c * w421579 * (2 * w421579 / (1 / 4)) ≤ 13 * w421579 ^ 4 := by
    linarith only [e, w376869, w694113, w341115, w887958, w578794]
  have h1 := mul_le_mul_of_nonneg_left w660186 w214987
  have h2 : D * (13 * w421579 ^ 4) ≤ w421579 * (13 * w421579 ^ 4) := mul_le_mul_of_nonneg_right w154208 (by positivity)
  have w574061 : w421579 * (13 * w421579 ^ 4) = 13 * w421579 ^ 5 := by ring
  have w022138 : w421579 ^ 5 ≤ w421579 ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
  linarith only [h1, h2, w574061, w022138, pow_nonneg w871604.le 6]

theorem w033351 {k r s c l S B : ℝ} (w596815 : c ≤ S) (hsq : (k * r) ^ 2 ≤ S ^ 2) (w871604 : 0 < S)
    (w336675 : 1 ≤ c) (hL : l ≤ S) (w881833 : s ≤ k * B) (hBS : k * B ≤ S) (w079252 : k * r ≤ S) (hs0 : 0 ≤ s)
    (w308160 : 0 ≤ c * (k * r) ^ 2 * l) :
    2 * k * r * (s + c * (k * r) ^ 2 * l) ≤ 2 * S * (S + S ^ 4) := by
  have ha : c * (k * r) ^ 2 * l ≤ S * S ^ 2 * S := by
    have hb : c * (k * r) ^ 2 ≤ S * S ^ 2 := mul_le_mul w596815 hsq (sq_nonneg _) w871604.le
    have hc0 : 0 ≤ c * (k * r) ^ 2 := mul_nonneg (by linarith only [w336675]) (sq_nonneg _)
    calc c * (k * r) ^ 2 * l ≤ c * (k * r) ^ 2 * S := mul_le_mul_of_nonneg_left hL hc0
      _ ≤ S * S ^ 2 * S := mul_le_mul_of_nonneg_right hb w871604.le
  have e : S * S ^ 2 * S = S ^ 4 := by ring
  have w660186 : s + c * (k * r) ^ 2 * l ≤ S + S ^ 4 := by linarith only [ha, e, w881833, hBS]
  have w186242 : 2 * k * r ≤ 2 * S := by linarith only [w079252]
  calc _ ≤ 2 * S * (s + c * (k * r) ^ 2 * l) :=
        mul_le_mul_of_nonneg_right w186242 (by linarith only [hs0, w308160])
    _ ≤ 2 * S * (S + S ^ 4) := mul_le_mul_of_nonneg_left w660186 (by linarith only [w871604])

end w883580.Field.v690086
