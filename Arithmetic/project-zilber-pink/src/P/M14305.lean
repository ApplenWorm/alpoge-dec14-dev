module
public import Mathlib

@[expose] public section

namespace w883580.Field.v690086.w998853

theorem w898768 {T β w856897 w809109 R : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ w856897) (w690640 : w856897 ≤ T)
    (hc0 : 0 ≤ w809109) (w251034 : w809109 ≤ T) (hR : 1 ≤ R) :
    0 ≤ w856897 * (β * R) + w809109 * w856897 * (w856897 * (R + 2)) * Real.log (2 * (w856897 * (R + 2)) / (T ^ 200)⁻¹) ∧
    w856897 * (β * R) + w809109 * w856897 * (w856897 * (R + 2)) * Real.log (2 * (w856897 * (R + 2)) / (T ^ 200)⁻¹) ≤
      β * (19 * T ^ 204 * R ^ 2) := by
  have w404670 : 0 < T := by linarith
  have hS : 0 < T ^ 200 := pow_pos w404670 200
  have hA : w856897 * (R + 2) ≤ 3 * T * R := by nlinarith
  have hA1 : 1 ≤ w856897 * (R + 2) := by nlinarith
  have w823810 : 0 ≤ Real.log (2 * (w856897 * (R + 2)) / (T ^ 200)⁻¹) := by
    rw [div_inv_eq_mul]
    apply Real.log_nonneg
    have : 1 ≤ T ^ 200 := one_le_pow₀ (by linarith)
    nlinarith
  have w463900 : Real.log (2 * (w856897 * (R + 2)) / (T ^ 200)⁻¹) ≤ 6 * T ^ 201 * R := by
    rw [div_inv_eq_mul]
    refine (Real.log_le_self (by positivity)).trans ?_
    have h1 : T ^ 201 = T * T ^ 200 := by ring
    rw [h1]
    have := mul_le_mul_of_nonneg_right hA hS.le
    nlinarith
  set w435135 := Real.log (2 * (w856897 * (R + 2)) / (T ^ 200)⁻¹) with w859586
  have w133564 : w809109 * w856897 ≤ T * T := mul_le_mul w251034 w690640 (by linarith) w404670.le
  have w199960 : 0 ≤ w809109 * w856897 := mul_nonneg hc0 (by linarith)
  have w147145 : w809109 * w856897 * (w856897 * (R + 2)) ≤ T * T * (3 * T * R) :=
    mul_le_mul w133564 hA (by linarith) (by positivity)
  have w137218 : 0 ≤ w809109 * w856897 * (w856897 * (R + 2)) := mul_nonneg w199960 (by linarith)
  have h2 : w809109 * w856897 * (w856897 * (R + 2)) * w435135 ≤ T * T * (3 * T * R) * (6 * T ^ 201 * R) :=
    mul_le_mul w147145 w463900 w823810 (by positivity)
  have w739633 : 0 ≤ w809109 * w856897 * (w856897 * (R + 2)) * w435135 := mul_nonneg w137218 w823810
  have h3 : w856897 * (β * R) ≤ T * (β * R) := mul_le_mul_of_nonneg_right w690640 (by positivity)
  have w687945 : 0 ≤ w856897 * (β * R) := by positivity
  have e : T * T * (3 * T * R) * (6 * T ^ 201 * R) = 18 * (T ^ 204 * R ^ 2) := by ring
  have w414016 : T ≤ T ^ 204 := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 204 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have w181890 : R ≤ R ^ 2 := by nlinarith
  have h4 : T * R ≤ T ^ 204 * R ^ 2 := mul_le_mul w414016 w181890 (by linarith) (by positivity)
  have w966046 : 0 ≤ T ^ 204 * R ^ 2 := by positivity
  have h5 : 18 * (T ^ 204 * R ^ 2) ≤ 18 * (β * (T ^ 204 * R ^ 2)) := by
    have := mul_le_mul_of_nonneg_right hβ w966046
    linarith
  have w911673 : T * (β * R) = β * (T * R) := by ring
  have h7 : β * (T * R) ≤ β * (T ^ 204 * R ^ 2) := mul_le_mul_of_nonneg_left h4 (by linarith)
  refine ⟨by linarith, ?_⟩
  have e2 : β * (19 * T ^ 204 * R ^ 2) = β * (T ^ 204 * R ^ 2) + 18 * (β * (T ^ 204 * R ^ 2)) := by ring
  rw [e2]
  linarith

theorem w501741 {T β w856897 w577489 w809109 R : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ w856897) (w690640 : w856897 ≤ T)
    (w579870 : 0 ≤ w577489) (w958299 : w577489 ≤ T) (hc0 : 0 ≤ w809109) (w251034 : w809109 ≤ T) (hR : 1 ≤ R) :
    w577489 * (8 * (w856897 * (R + 2)) * w856897 ^ 3 * (w856897 * (β * R) + w809109 * w856897 * (w856897 * (R + 2)) *
      Real.log (2 * (w856897 * (R + 2)) / (T ^ 200)⁻¹))) / ((T ^ 200)⁻¹) ^ 3 ≤ β * (T ^ 1000 * R ^ 3) := by
  obtain ⟨hI0, hI⟩ := w898768 hT hβ hN1 w690640 hc0 w251034 hR
  have w404670 : 0 < T := by linarith
  have hA : w856897 * (R + 2) ≤ 3 * T * R := by nlinarith
  have w671926 : 0 ≤ w856897 * (R + 2) := by nlinarith
  have w360284 : w856897 ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by linarith) w690640 3
  rw [div_eq_mul_inv, inv_pow, inv_inv]
  set I := w856897 * (β * R) + w809109 * w856897 * (w856897 * (R + 2)) * Real.log (2 * (w856897 * (R + 2)) / (T ^ 200)⁻¹) with w414730
  have h1 : 8 * (w856897 * (R + 2)) * w856897 ^ 3 ≤ 8 * (3 * T * R) * T ^ 3 :=
    mul_le_mul (by linarith) w360284 (by positivity) (by positivity)
  have w754179 : 0 ≤ 8 * (w856897 * (R + 2)) * w856897 ^ 3 := mul_nonneg (by linarith) (by positivity)
  have h2 : 8 * (w856897 * (R + 2)) * w856897 ^ 3 * I ≤ 8 * (3 * T * R) * T ^ 3 * (β * (19 * T ^ 204 * R ^ 2)) :=
    mul_le_mul h1 hI hI0 (by positivity)
  have h3 : w577489 * (8 * (w856897 * (R + 2)) * w856897 ^ 3 * I) ≤
      T * (8 * (3 * T * R) * T ^ 3 * (β * (19 * T ^ 204 * R ^ 2))) :=
    mul_le_mul w958299 h2 (mul_nonneg w754179 hI0) w404670.le
  have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (T ^ 200) ^ 3)
  refine h4.trans ?_
  have e : T * (8 * (3 * T * R) * T ^ 3 * (β * (19 * T ^ 204 * R ^ 2))) * (T ^ 200) ^ 3 =
      456 * T ^ 809 * (β * R ^ 3) := by ring
  rw [e]
  have w956519 : (456 : ℝ) ≤ T ^ 191 := by
    have : T ^ 2 ≤ T ^ 191 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have h5 : 456 * T ^ 809 ≤ T ^ 1000 := by
    have e2 : T ^ 1000 = T ^ 809 * T ^ 191 := by ring
    rw [e2]
    have := mul_le_mul_of_nonneg_left w956519 (pow_pos w404670 809).le
    linarith
  have := mul_le_mul_of_nonneg_right h5 (by positivity : (0 : ℝ) ≤ β * R ^ 3)
  have w694113 : β * (T ^ 1000 * R ^ 3) = T ^ 1000 * (β * R ^ 3) := by ring
  rw [w694113]
  exact this

theorem w424557 {T β w856897 w809109 w056814 R : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ w856897) (w690640 : w856897 ≤ T)
    (hc0 : 0 ≤ w809109) (w251034 : w809109 ≤ T) (w847779 : 0 ≤ w056814) (w106705 : w056814 ≤ β * T ^ 2) (hR : 1 ≤ R) :
    w056814 * (w856897 * (β * R) + w809109 * w856897 * (w856897 * (R + 2)) *
      Real.log (2 * (w856897 * (R + 2)) / (T ^ 200)⁻¹)) ≤ β ^ 2 * (T ^ 1000 * R ^ 3) := by
  obtain ⟨hI0, hI⟩ := w898768 hT hβ hN1 w690640 hc0 w251034 hR
  have w404670 : 0 < T := by linarith
  have h1 := mul_le_mul w106705 hI hI0 (by positivity)
  refine h1.trans ?_
  have e : β * T ^ 2 * (β * (19 * T ^ 204 * R ^ 2)) = β ^ 2 * (19 * T ^ 206 * R ^ 2) := by ring
  rw [e]
  have w164070 : 19 * T ^ 206 ≤ T ^ 1000 := by
    have e2 : T ^ 1000 = T ^ 206 * T ^ 794 := by ring
    have : T ^ 2 ≤ T ^ 794 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h' : (19 : ℝ) ≤ T ^ 794 := by nlinarith
    rw [e2]
    have := mul_le_mul_of_nonneg_left h' (pow_pos w404670 206).le
    linarith
  have w037463 : R ^ 2 ≤ R ^ 3 := pow_le_pow_right₀ hR (by norm_num)
  have h2 : 19 * T ^ 206 * R ^ 2 ≤ T ^ 1000 * R ^ 3 :=
    mul_le_mul w164070 w037463 (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

theorem w673232 {T β w856897 w577489 w809109 Λ : ℝ} {cH : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ w856897) (w690640 : w856897 ≤ T)
    (w579870 : 0 ≤ w577489) (w958299 : w577489 ≤ T) (hc0 : 0 ≤ w809109) (w251034 : w809109 ≤ T) (hΛ : (β * T) ^ (3 * cH + 1000) ≤ Λ) :
    w577489 * (8 * (w856897 * (T ^ cH + 2)) * w856897 ^ 3 * (w856897 * (β * T ^ cH) + w809109 * w856897 * (w856897 * (T ^ cH + 2)) *
      Real.log (2 * (w856897 * (T ^ cH + 2)) / (T ^ 200)⁻¹))) / ((T ^ 200)⁻¹) ^ 3 ≤ Λ := by
  have hR : 1 ≤ T ^ cH := one_le_pow₀ (by linarith)
  refine (w501741 hT hβ hN1 w690640 w579870 w958299 hc0 w251034 hR).trans (le_trans ?_ hΛ)
  have w404670 : 0 < T := by linarith
  have hb : β ≤ β ^ (3 * cH + 1000) := by
    have := pow_le_pow_right₀ hβ (show 1 ≤ 3 * cH + 1000 by omega)
    simpa using this
  have e : (β * T) ^ (3 * cH + 1000) = β ^ (3 * cH + 1000) * (T ^ 1000 * (T ^ cH) ^ 3) := by
    rw [mul_pow, ← pow_mul, pow_add T]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

theorem w588378 {T β w856897 w809109 w056814 : ℝ} {cH : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ w856897) (w690640 : w856897 ≤ T)
    (hc0 : 0 ≤ w809109) (w251034 : w809109 ≤ T) (w847779 : 0 ≤ w056814) (w106705 : w056814 ≤ β * T ^ 2) :
    w056814 * (w856897 * (β * T ^ cH) + w809109 * w856897 * (w856897 * (T ^ cH + 2)) *
      Real.log (2 * (w856897 * (T ^ cH + 2)) / (T ^ 200)⁻¹)) ≤ (β * T) ^ (3 * cH + 1000) := by
  have hR : 1 ≤ T ^ cH := one_le_pow₀ (by linarith)
  refine (w424557 hT hβ hN1 w690640 hc0 w251034 w847779 w106705 hR).trans ?_
  have w404670 : 0 < T := by linarith
  have hb : β ^ 2 ≤ β ^ (3 * cH + 1000) := pow_le_pow_right₀ hβ (by omega)
  have e : (β * T) ^ (3 * cH + 1000) = β ^ (3 * cH + 1000) * (T ^ 1000 * (T ^ cH) ^ 3) := by
    rw [mul_pow, ← pow_mul, pow_add T]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

end w883580.Field.v690086.w998853
