module
public import P.M86888

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module

private theorem w741265 {κ c h L A l M : ℝ} (hκ₁ : 1 ≤ κ) (hκ : κ < 6 / 5) (hc : 0 ≤ c)
    (hL : 1 ≤ L) (hM : 0 ≤ M) (w671926 : 0 ≤ A) (hA : A < 8) (w308160 : 0 ≤ l) (hl : l ≤ A)
    (hm : κ * (5 / 6 + 2 / M + 2 * ((1 - 5 * κ / 6) / 10 ^ 4)) ≤ 1 - 3 * (1 - 5 * κ / 6) / 5)
    (hb : h ≤ (κ * (l + L + (1 - 5 * κ / 6) / 10 ^ 4 + 2 * A) + c + A) /
      (1 - κ * (5 / 6 + 1 / M + (1 - 5 * κ / 6) / 10 ^ 4))) :
    h + 1 ≤ 100 * (1 + c) * L / (1 - 5 * κ / 6) := by
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have w336326 : 0 ≤ κ := by linarith
  have ht : 0 ≤ 1 / M := by positivity
  have hε : 0 ≤ (1 - 5 * κ / 6) / 10 ^ 4 := by positivity
  have h2 : (2 : ℝ) / M = 2 * (1 / M) := by ring
  rw [h2] at hm
  have hD : 3 * (1 - 5 * κ / 6) / 5 ≤ 1 - κ * (5 / 6 + 1 / M + (1 - 5 * κ / 6) / 10 ^ 4) := by
    nlinarith [mul_nonneg w336326 ht, mul_nonneg w336326 hε]
  have w348293 : 0 < 1 - κ * (5 / 6 + 1 / M + (1 - 5 * κ / 6) / 10 ^ 4) := by linarith
  have hb' := (le_div_iff₀ w348293).mp hb
  have hX : 0 ≤ l + L + (1 - 5 * κ / 6) / 10 ^ 4 + 2 * A := by linarith
  have hN : κ * (l + L + (1 - 5 * κ / 6) / 10 ^ 4 + 2 * A) ≤
      6 / 5 * (l + L + (1 - 5 * κ / 6) / 10 ^ 4 + 2 * A) :=
    mul_le_mul_of_nonneg_right hκ.le hX
  have w916902 : c ≤ c * L := by nlinarith
  rw [le_div_iff₀ hη]
  rcases le_or_gt 0 h with hh | hh
  · have w361625 := mul_le_mul_of_nonneg_left hD hh
    nlinarith
  · nlinarith

theorem w084178 {κ c h : ℝ} {p : ℕ} (hκ₁ : 1 ≤ κ) (hκ : κ < 6 / 5) (hc : 0 ≤ c)
    (hL : 1 ≤ log p)
    (hb : h ≤ (κ * (log ((6 * p : ℕ) : ℝ) + (1 - 5 * κ / 6) / 10 ^ 4 + 2 * log 1728) + c +
        log 1728) /
      (1 - κ * (5 / 6 + 1 / ⌈8 / (1 - 5 * κ / 6)⌉₊ + (1 - 5 * κ / 6) / 10 ^ 4))) :
    h + 1 ≤ 100 * (1 + c) * log p / (1 - 5 * κ / 6) := by
  have hp : (p : ℝ) ≠ 0 := by
    rintro h0
    rw [h0, log_zero] at hL
    norm_num at hL
  have w911673 : log ((6 * p : ℕ) : ℝ) = log 6 + log p := by
    push_cast
    exact log_mul (by norm_num) hp
  rw [w911673] at hb
  exact w741265 hκ₁ hκ hc hL (Nat.cast_nonneg _) (log_nonneg (by norm_num))
    w305711 (log_nonneg (by norm_num)) (log_le_log (by norm_num) (by norm_num))
    (w639643 hκ₁ hκ) hb

private theorem w792667 {κ c h₁ h₂ P Q₁ Q₂ L A l M : ℝ} (hκ₁ : 1 ≤ κ) (hκ : κ < 6 / 5)
    (hc : 0 ≤ c) (hL : 1 ≤ L) (w671926 : 0 ≤ A) (hA : A < 8) (w308160 : 0 ≤ l) (hl : l ≤ A)
    (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂)
    (hm : κ * (5 / 6 + 2 / M + 2 * ((1 - 5 * κ / 6) / 10 ^ 4)) ≤ 1 - 3 * (1 - 5 * κ / 6) / 5)
    (hP : P ≤ (1 - 5 * κ / 6) / 10 ^ 4 * (h₁ + h₂ + 1))
    (hQ₁ : Q₁ ≤ h₁ / M) (hQ₂ : Q₂ ≤ h₂ / M)
    (hb₁ : h₁ ≤ κ * (l + L + (5 / 6 + 1 / M) * h₁ + P + Q₂ + 2 * A) + c + A)
    (hb₂ : h₂ ≤ κ * (l + L + (5 / 6 + 1 / M) * h₂ + P + Q₁ + 2 * A) + c + A) :
    h₁ + h₂ + 1 ≤ 200 * (1 + c) * L / (1 - 5 * κ / 6) := by
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have w336326 : 0 ≤ κ := by linarith
  have hH : 0 ≤ h₁ + h₂ := by linarith
  have e₁ := mul_le_mul_of_nonneg_left hQ₁ w336326
  have e₂ := mul_le_mul_of_nonneg_left hQ₂ w336326
  have e₃ := mul_le_mul_of_nonneg_left hP w336326
  have e₄ := mul_le_mul_of_nonneg_left hm hH
  have hS : (h₁ + h₂) * (3 * (1 - 5 * κ / 6) / 5) ≤
      κ * (2 * l + 2 * L + 2 * ((1 - 5 * κ / 6) / 10 ^ 4) + 4 * A) + 2 * c + 2 * A := by
    have w889257 : h₁ / M = h₁ * (1 / M) := by ring
    have w889174 : h₂ / M = h₂ * (1 / M) := by ring
    have w209487 : (2 : ℝ) / M = 2 * (1 / M) := by ring
    rw [w889257] at e₁
    rw [w889174] at e₂
    rw [w209487] at e₄
    linarith
  have hX : 0 ≤ 2 * l + 2 * L + 2 * ((1 - 5 * κ / 6) / 10 ^ 4) + 4 * A := by
    have : 0 ≤ (1 - 5 * κ / 6) / 10 ^ 4 := by positivity
    linarith
  have hN := mul_le_mul_of_nonneg_right hκ.le hX
  have w916902 : c ≤ c * L := by nlinarith
  rw [le_div_iff₀ hη]
  nlinarith

theorem w909735 {κ c h₁ h₂ P Q₁ Q₂ : ℝ} {p : ℕ} (hκ₁ : 1 ≤ κ) (hκ : κ < 6 / 5)
    (hc : 0 ≤ c) (hL : 1 ≤ log p) (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂)
    (hP : P ≤ (1 - 5 * κ / 6) / 10 ^ 4 * (h₁ + h₂ + 1))
    (hQ₁ : Q₁ ≤ h₁ / ⌈8 / (1 - 5 * κ / 6)⌉₊) (hQ₂ : Q₂ ≤ h₂ / ⌈8 / (1 - 5 * κ / 6)⌉₊)
    (hb₁ : h₁ ≤ κ * (log ((6 * p : ℕ) : ℝ) + (5 / 6 + 1 / ⌈8 / (1 - 5 * κ / 6)⌉₊) * h₁ + P + Q₂ +
      2 * log 1728) + c + log 1728)
    (hb₂ : h₂ ≤ κ * (log ((6 * p : ℕ) : ℝ) + (5 / 6 + 1 / ⌈8 / (1 - 5 * κ / 6)⌉₊) * h₂ + P + Q₁ +
      2 * log 1728) + c + log 1728) :
    h₁ + h₂ + 1 ≤ 200 * (1 + c) * log p / (1 - 5 * κ / 6) := by
  have hp : (p : ℝ) ≠ 0 := by
    rintro h0
    rw [h0, log_zero] at hL
    norm_num at hL
  have w911673 : log ((6 * p : ℕ) : ℝ) = log 6 + log p := by
    push_cast
    exact log_mul (by norm_num) hp
  rw [w911673] at hb₁ hb₂
  exact w792667 hκ₁ hκ hc hL (log_nonneg (by norm_num))
    w305711 (log_nonneg (by norm_num)) (log_le_log (by norm_num) (by norm_num)) hh₁ hh₂
    (w639643 hκ₁ hκ) hP hQ₁ hQ₂ hb₁ hb₂

end w387988
