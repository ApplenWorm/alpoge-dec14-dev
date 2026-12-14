module
public import P.M09968
public import P.M52348

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580.Field.v690086.w530294
open w883580.w481519

theorem w046628 {T P Q D U H : ℝ} {cS : ℕ} (hT : 100 ≤ T) (hP : P ≤ T ^ 3)
    (hD1 : 1 ≤ D) (w152520 : 0 ≤ H) (hH : H ≤ 2 * T ^ 41)
    (w826361 : D * T ^ (12 * cS + 265) ≤ 2 * Q) (w623420 : Q ≤ 2 * U * T ^ 41) (w639430 : U * T ^ 41 ≤ Q) :
    P * H * D * T ^ 41 ≤ Q ∧ D * H ^ 2 * (T ^ 3) ^ cS ≤ U ∧
      4 * P * (D * H ^ 2) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * U ∧ D * H ^ 2 ≤ U ∧ U ≤ Q := by
  have w404670 : (0:ℝ) < T := by linarith
  have w857782 : (1:ℝ) ≤ T := by linarith
  have hD0 : (0:ℝ) ≤ D := by linarith
  have w462571 : ∀ a b : ℕ, a ≤ b → T ^ a ≤ T ^ b := fun a b hab => pow_le_pow_right₀ w857782 hab
  have w258905 : (0:ℝ) < T ^ 41 := pow_pos w404670 _
  have hsq : H ^ 2 ≤ 4 * T ^ 82 := by
    have e : 4 * T ^ 82 = (2 * T ^ 41) ^ 2 := by rw [mul_pow, ← pow_mul]; norm_num
    rw [e]; exact pow_le_pow_left₀ w152520 hH 2
  have w036682 : D * T ^ (12 * cS + 224) ≤ 4 * U := by
    have h1 : D * T ^ (12 * cS + 265) ≤ 4 * U * T ^ 41 := by linarith
    have hsplit : T ^ (12 * cS + 265) = T ^ (12 * cS + 224) * T ^ 41 := by
      rw [← pow_add]
    rw [hsplit, ← mul_assoc] at h1
    exact le_of_mul_le_mul_right h1 w258905
  have w416294 : 0 ≤ U := by
    have : 0 ≤ D * T ^ (12 * cS + 224) := by positivity
    linarith
  have w970510 : U ≤ Q := by
    have : U * 1 ≤ U * T ^ 41 := mul_le_mul_of_nonneg_left (one_le_pow₀ w857782) w416294
    linarith
  have w050718 : (0:ℝ) ≤ T ^ 3 := by positivity
  have ha : P * H * D * T ^ 41 ≤ Q := by
    have h1 : P * H ≤ T ^ 3 * (2 * T ^ 41) := by
      rcases le_total 0 P with hP0 | hP0
      · exact mul_le_mul hP hH w152520 w050718
      · have : P * H ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hP0 w152520
        have : 0 ≤ T ^ 3 * (2 * T ^ 41) := by positivity
        linarith
    have h2 : P * H * D * T ^ 41 ≤ T ^ 3 * (2 * T ^ 41) * D * T ^ 41 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hD0) (by positivity)
    have h3 : 4 * T ^ 85 ≤ T ^ (12 * cS + 265) := by
      have e : T ^ (12 * cS + 265) = T ^ 85 * T ^ (12 * cS + 180) := by
        rw [← pow_add]; exact congrArg _ (by omega)
      rw [e]
      have : (4:ℝ) ≤ T ^ (12 * cS + 180) :=
        le_trans (by linarith : (4:ℝ) ≤ T) (by simpa using w462571 1 (12 * cS + 180) (by omega))
      have := mul_le_mul_of_nonneg_left this (pow_pos w404670 85).le
      linarith
    have h4 : D * (4 * T ^ 85) ≤ D * T ^ (12 * cS + 265) := mul_le_mul_of_nonneg_left h3 hD0
    have e : T ^ 3 * (2 * T ^ 41) * D * T ^ 41 = 2 * (D * T ^ 85) := by ring
    linarith
  have hb : D * H ^ 2 * (T ^ 3) ^ cS ≤ U := by
    rw [← pow_mul]
    have h1 : D * H ^ 2 * T ^ (3 * cS) ≤ D * (4 * T ^ 82) * T ^ (3 * cS) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hD0) (by positivity)
    have w306891 : 16 * T ^ (82 + 3 * cS) ≤ T ^ (12 * cS + 224) := by
      have e : T ^ (12 * cS + 224) = T ^ (82 + 3 * cS) * T ^ (9 * cS + 142) := by
        rw [← pow_add]; exact congrArg _ (by omega)
      rw [e]
      have : (16:ℝ) ≤ T ^ (9 * cS + 142) :=
        le_trans (by linarith : (16:ℝ) ≤ T) (by simpa using w462571 1 (9 * cS + 142) (by omega))
      have := mul_le_mul_of_nonneg_left this (pow_pos w404670 (82 + 3 * cS)).le
      linarith
    have h2 : D * (16 * T ^ (82 + 3 * cS)) ≤ D * T ^ (12 * cS + 224) := mul_le_mul_of_nonneg_left w306891 hD0
    have e : D * (4 * T ^ 82) * T ^ (3 * cS) = 4 * (D * T ^ (82 + 3 * cS)) := by rw [pow_add]; ring
    have e2 : D * (16 * T ^ (82 + 3 * cS)) = 16 * (D * T ^ (82 + 3 * cS)) := by ring
    linarith
  have hc : 4 * P * (D * H ^ 2) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * U := by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have w795290 : 0 ≤ D * H ^ 2 := by positivity
    have h1 : 4 * P * (D * H ^ 2) ≤ 4 * T ^ 3 * (D * (4 * T ^ 82)) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hsq hD0) w795290 (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_pos w404670 (4 * (3 * cS + 30) + 4)).le
    have w008945 : 64 * T ^ (12 * cS + 209) ≤ T ^ (12 * cS + 224) := by
      have e : T ^ (12 * cS + 224) = T ^ (12 * cS + 209) * T ^ 15 := by rw [← pow_add]
      rw [e]
      have : (64:ℝ) ≤ T ^ 15 := le_trans (by linarith : (64:ℝ) ≤ T) (by simpa using w462571 1 15 (by omega))
      have := mul_le_mul_of_nonneg_left this (pow_pos w404670 (12 * cS + 209)).le
      linarith
    have h3 : D * (64 * T ^ (12 * cS + 209)) ≤ D * T ^ (12 * cS + 224) := mul_le_mul_of_nonneg_left w008945 hD0
    have e : 4 * T ^ 3 * (D * (4 * T ^ 82)) * T ^ (4 * (3 * cS + 30) + 4) = 16 * (D * T ^ (12 * cS + 209)) := by
      rw [show 4 * (3 * cS + 30) + 4 = 12 * cS + 124 by ring, show 12 * cS + 209 = 12 * cS + 124 + 85 by ring]; ring
    have e2 : D * (64 * T ^ (12 * cS + 209)) = 64 * (D * T ^ (12 * cS + 209)) := by ring
    linarith
  have hd : D * H ^ 2 ≤ U := by
    have : D * H ^ 2 * 1 ≤ D * H ^ 2 * (T ^ 3) ^ cS :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ (one_le_pow₀ w857782)) (by positivity)
    linarith
  exact ⟨ha, hb, hc, hd, w970510⟩

theorem w787808 {T β w208879 τ P : ℝ} {ch cS q h : ℕ} (hT : 100 ≤ T)
    (hβ : T ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000 + 3) ≤ β) (w515559 : 1 ≤ w208879)
    (hq : w208879 * (β * T) ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000 + 3) ≤ q)
    (w142431 : Real.log q ≤ T) (hP : P ≤ T ^ 3) (hτ : β⁻¹ ≤ τ)
    (w420040 : T ^ 41 ≤ h) (w004599 : (h : ℝ) ≤ 2 * T ^ 41) :
    ∃ w026565 w076694 : ℕ, 1 ≤ w026565 ∧ 1 ≤ w076694 ∧ (w076694 : ℝ) * T ^ 41 ≤ q ∧ (q : ℝ) ≤ 2 * w026565 * T ^ (12 * cS + 265) ∧
      P * h * w026565 * T ^ 41 ≤ q ∧
      w208879 * (β * T ^ 3) ^ cS ≤ ((w026565 * h ^ 2 : ℕ) : ℝ) ∧ ((w026565 * h ^ 2 : ℕ) : ℝ) * (T ^ 3) ^ cS ≤ w076694 ∧
      4 * P * ((w026565 * h ^ 2 : ℕ) : ℝ) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * w076694 ∧
      4 * w208879 ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * ((w026565 * h ^ 2 : ℕ) : ℝ) ∧
      w208879 * (β * T) ^ ch ≤ (w076694 : ℝ) ∧ (w076694 : ℝ) ≤ Real.exp T ∧
      w208879 * (β * T) ^ ch ≤ ((w026565 * h ^ 2 : ℕ) : ℝ) ∧ ((w026565 * h ^ 2 : ℕ) : ℝ) ≤ Real.exp T ∧
      10 * w208879 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * w076694 ∧
      10 * w208879 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * ((w026565 * h ^ 2 : ℕ) : ℝ) ∧
      10 * w208879 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * q ∧
      (w076694 : ℝ) ≤ q ∧ ((w026565 * h ^ 2 : ℕ) : ℝ) ≤ q := by
  have w404670 : (0:ℝ) < T := by linarith
  have w857782 : (1:ℝ) ≤ T := by linarith
  have w414347 : (0:ℝ) < w208879 := by linarith
  have hC : 20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000 + 3 =
      (12 * cS + 265) + 41 + (41 * ch + 120 * cS + 1759) := by omega
  rw [hC] at hβ hq
  set k := 12 * cS + 265 with hk
  set E := 41 * ch + 120 * cS + 1759 with hE
  clear_value k E
  have w195375 : 1 ≤ β := le_trans (one_le_pow₀ w857782) hβ
  clear hβ
  have w703352 : T ≤ β * T := le_mul_of_one_le_left w404670.le w195375
  have w850534 : β ≤ β * T := le_mul_of_one_le_right (by linarith) w857782
  set B := β * T with hB
  clear_value B
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have w354155 : 100 ≤ B := by linarith
  have w550553 : 1 ≤ B ^ E := one_le_pow₀ hB1
  have w630199 : 0 < T ^ k := pow_pos w404670 _
  have w462345 : 0 < T ^ 41 := pow_pos w404670 _
  set Q : ℝ := (q : ℝ) with hQ
  clear_value Q
  have w146646 : w208879 * T ^ k * T ^ 41 * B ^ E ≤ Q := by
    calc w208879 * T ^ k * T ^ 41 * B ^ E ≤ w208879 * B ^ k * B ^ 41 * B ^ E := by gcongr
      _ = w208879 * B ^ (k + 41 + E) := by rw [pow_add, pow_add]; ring
      _ ≤ Q := hq
  clear hq
  have w305288 : T ^ k * T ^ 41 ≤ Q := by
    have : T ^ k * T ^ 41 ≤ w208879 * T ^ k * T ^ 41 * B ^ E := by
      have h1 : (1:ℝ) ≤ w208879 * B ^ E := by nlinarith
      nlinarith [mul_pos w630199 (pow_pos w404670 41)]
    linarith
  have w258905 : (1:ℝ) ≤ T ^ 41 := one_le_pow₀ w857782
  have w307765 : 0 < Q := by nlinarith [mul_pos w630199 (pow_pos w404670 41)]
  set w026565 := ⌈Q / T ^ k⌉₊ with w065424
  set w076694 := ⌊Q / T ^ 41⌋₊ with w127002
  have w415825 : 1 ≤ Q / T ^ k := by rw [le_div_iff₀ w630199]; nlinarith
  have hD1 : Q / T ^ k ≤ w026565 := Nat.le_ceil _
  have w750152 : (w026565 : ℝ) < Q / T ^ k + 1 := Nat.ceil_lt_add_one (by positivity)
  have w838079 : Q ≤ w026565 * T ^ k := by rw [div_le_iff₀ w630199] at hD1; linarith
  have w826361 : (w026565 : ℝ) * T ^ k ≤ 2 * Q := by
    have : (w026565 : ℝ) ≤ 2 * (Q / T ^ k) := by linarith
    calc (w026565 : ℝ) * T ^ k ≤ 2 * (Q / T ^ k) * T ^ k := by gcongr
      _ = 2 * Q := by field_simp
  have w634781 : T ^ 41 * T ^ 2 ≤ T ^ k * T ^ 41 := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ w857782 (by omega)
  have w988565 : 2 ≤ Q / T ^ 41 := by
    rw [le_div_iff₀ w462345]
    have h2 : (2:ℝ) ≤ T ^ 2 := by nlinarith
    have : T ^ 41 * 2 ≤ T ^ 41 * T ^ 2 := mul_le_mul_of_nonneg_left h2 w462345.le
    linarith
  have w721042 : (w076694 : ℝ) ≤ Q / T ^ 41 := Nat.floor_le (by positivity)
  have w315701 : Q / T ^ 41 < w076694 + 1 := Nat.lt_floor_add_one _
  have w639430 : (w076694 : ℝ) * T ^ 41 ≤ Q := by rw [le_div_iff₀ w462345] at w721042; linarith
  have w623420 : Q ≤ 2 * w076694 * T ^ 41 := by
    have : Q / T ^ 41 ≤ 2 * w076694 := by linarith
    rw [div_le_iff₀ w462345] at this; linarith
  have w750035 : (1 : ℝ) ≤ w026565 := by linarith
  have w882280 : (1 : ℝ) ≤ w076694 := by linarith
  have hD0 : (0:ℝ) < w026565 := by linarith
  have w767044 : (0 : ℝ) ≤ h := by positivity
  have w201966 : (1 : ℝ) ≤ T ^ 82 := one_le_pow₀ w857782
  have w896916 : T ^ 82 ≤ (h : ℝ) ^ 2 := by
    have e : T ^ 82 = (T ^ 41) ^ 2 := by rw [← pow_mul]
    rw [e]; exact pow_le_pow_left₀ w462345.le w420040 2
  have w209457 : (w026565 : ℝ) ≤ w026565 * (h : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (le_trans w201966 w896916) hD0.le; linarith
  have w881476 : 0 ≤ w208879 * B ^ E := by positivity
  have w396822 : w208879 * B ^ E ≤ w026565 := by
    have h0 : w208879 * B ^ E ≤ w208879 * B ^ E * T ^ 41 := by
      have := mul_le_mul_of_nonneg_left w258905 w881476; linarith
    have h1 : w208879 * B ^ E * T ^ 41 * T ^ k ≤ w026565 * T ^ k := by
      have e : w208879 * B ^ E * T ^ 41 * T ^ k = w208879 * T ^ k * T ^ 41 * B ^ E := by ring
      linarith
    have h2 := le_of_mul_le_mul_right h1 w630199
    linarith
  have w944431 : (2 : ℝ) * T ^ 41 ≤ T ^ k * T ^ 41 := by
    have : (2 : ℝ) ≤ T ^ 2 := le_trans (by linarith : (2:ℝ) ≤ T) (by simpa using pow_le_pow_right₀ w857782 (show 1 ≤ 2 by omega))
    have := mul_le_mul_of_nonneg_left this w462345.le
    linarith
  have w123368 : w208879 * B ^ E ≤ w076694 := by
    have h1 : w208879 * B ^ E * (2 * T ^ 41) ≤ w208879 * B ^ E * (T ^ k * T ^ 41) := mul_le_mul_of_nonneg_left w944431 w881476
    have h2 : w208879 * B ^ E * (2 * T ^ 41) ≤ w076694 * (2 * T ^ 41) := by
      have e : w208879 * B ^ E * (T ^ k * T ^ 41) = w208879 * T ^ k * T ^ 41 * B ^ E := by ring
      have e2 : (w076694 : ℝ) * (2 * T ^ 41) = 2 * w076694 * T ^ 41 := by ring
      linarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  have w965036 : w208879 * B ^ E ≤ Q := by
    have h1 : (1 : ℝ) ≤ T ^ k * T ^ 41 := le_trans (by linarith [one_le_pow₀ (n := 41) w857782] : (1:ℝ) ≤ 2 * T ^ 41) w944431
    have := mul_le_mul_of_nonneg_left h1 w881476
    have e : w208879 * B ^ E * (T ^ k * T ^ 41) = w208879 * T ^ k * T ^ 41 * B ^ E := by ring
    linarith
  have hX : ((w026565 * h ^ 2 : ℕ) : ℝ) = w026565 * (h : ℝ) ^ 2 := by push_cast; ring
  have w525367 : 41 * ch + 120 * cS + 1759 ≤ E := le_of_eq hE.symm
  obtain ⟨a1, a2, a3, w560602⟩ := w044622 hT w195375 hB hτ w515559 w525367 w123368
  obtain ⟨w747348, w583709, w462446, w810668⟩ := w044622 hT w195375 hB hτ w515559 w525367 (le_trans w396822 w209457)
  obtain ⟨-, -, -, w905775⟩ := w044622 hT w195375 hB hτ w515559 w525367 w965036
  rw [hk] at w826361
  obtain ⟨u1, w780697, w991243, u4, w801816⟩ := w046628 (H := (h : ℝ)) hT hP w750035 w767044 w004599 w826361 w623420 w639430
  have w775879 : Q ≤ Real.exp T := (Real.log_le_iff_le_exp w307765).1 w142431
  refine ⟨w026565, w076694, ?_⟩
  rw [hX]
  refine ⟨by exact_mod_cast w750035, by exact_mod_cast w882280, w639430, ?_, u1, w747348, w780697, w991243, w462446, a2, w801816.trans w775879, w583709,
    u4.trans (w801816.trans w775879), w560602, w810668, w905775, w801816, u4.trans w801816⟩
  have := mul_pos hD0 w630199
  linarith


theorem w507389 {T β Λ d w809109 : ℝ} {ch cS N : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β)
    (hΛ : (β * T) ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000) ≤ Λ)
    (hN1 : 1 ≤ N) (hN : (N : ℝ) ≤ 3 * T) (w579870 : 0 ≤ d) (hd : d ≤ T) (w628739 : 0 ≤ w809109) (w916902 : w809109 ≤ T) :
    d * (8 * (N * (T ^ ch + 2)) * N ^ 3 * (N * (β * T ^ ch) + w809109 * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹))) / ((T ^ (3 * cS + 3))⁻¹ / 2) ^ 3 ≤ Λ ∧
    N * (T ^ (3 * cS + 30))⁻¹ + (T ^ (3 * cS + 3))⁻¹ / 2 ≤ 1 / 10 ∧
    41 * N * (T ^ (3 * cS + 30))⁻¹ + (T ^ (3 * cS + 3))⁻¹ / 2 ≤ (T ^ (3 * cS + 3))⁻¹ ∧
    2 * (N * (T ^ ch + 2)) ≤ (β * T) ^ (2 * (ch + 2) + 3 * cS + 40) ∧
    N * (β * T ^ ch) + w809109 * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) ≤ (β * T) ^ (2 * (ch + 2) + 3 * cS + 40) := by
  obtain ⟨t1, t2, w823203, w748634, w874698⟩ := w844187 (ch := ch + 2) (cS := cS) (N := N) hT hβ hΛ hN1 hN
  have w404670 : (0:ℝ) < T := by linarith
  have w857782 : (1:ℝ) ≤ T := by linarith
  have hR1 : (1:ℝ) ≤ T ^ ch := one_le_pow₀ w857782
  have w181890 : T ^ ch ≤ T ^ (ch + 2) := pow_le_pow_right₀ w857782 (by omega)
  have hTR : T * (T ^ ch + 2) ≤ T ^ (ch + 2) + 2 := by
    have e1 : T ^ (ch + 2) = T * T * T ^ ch := by rw [pow_add]; ring
    have h2 : (2:ℝ) ≤ T * T ^ ch := by nlinarith
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ T - 1) (by linarith : (0:ℝ) ≤ T * T ^ ch - 2)]
  have hdR : d * (T ^ ch + 2) ≤ T ^ (ch + 2) + 2 :=
    (mul_le_mul_of_nonneg_right hd (by linarith)).trans hTR
  have hcR : w809109 * (T ^ ch + 2) ≤ 2000 * (T ^ (ch + 2) + 2) :=
    (mul_le_mul_of_nonneg_right w916902 (by linarith)).trans (hTR.trans (by linarith))
  have w595136 : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have he0 : (0:ℝ) < (T ^ (3 * cS + 30))⁻¹ := by positivity
  have hx : (0:ℝ) < 2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹ := by positivity
  have hL : Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) ≤ Real.log (2 * (N * (T ^ (ch + 2) + 2)) / (T ^ (3 * cS + 30))⁻¹) :=
    Real.log_le_log hx (div_le_div_of_nonneg_right (by nlinarith) he0.le)
  have w262360 : 0 ≤ Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) := by
    apply Real.log_nonneg
    rw [div_inv_eq_mul]
    exact one_le_mul_of_one_le_of_one_le (by nlinarith) (one_le_pow₀ w857782)
  have hX : N * (β * T ^ ch) + w809109 * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) ≤ N * (β * T ^ (ch + 2)) + 2000 * N * (N * (T ^ (ch + 2) + 2)) * Real.log (2 * (N * (T ^ (ch + 2) + 2)) / (T ^ (3 * cS + 30))⁻¹) := by
    have p1 : (N : ℝ) * (β * T ^ ch) ≤ N * (β * T ^ (ch + 2)) := by gcongr
    have p2 : w809109 * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) ≤
        2000 * N * (N * (T ^ (ch + 2) + 2)) * Real.log (2 * (N * (T ^ (ch + 2) + 2)) / (T ^ (3 * cS + 30))⁻¹) := by
      have hNN : (0:ℝ) ≤ N * N := by positivity
      calc w809109 * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)
          = (w809109 * (T ^ ch + 2)) * (N * N * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)) := by ring
        _ ≤ (2000 * (T ^ (ch + 2) + 2)) * (N * N * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)) :=
          mul_le_mul_of_nonneg_right hcR (mul_nonneg hNN w262360)
        _ ≤ (2000 * (T ^ (ch + 2) + 2)) * (N * N * Real.log (2 * (N * (T ^ (ch + 2) + 2)) / (T ^ (3 * cS + 30))⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL hNN) (by positivity)
        _ = _ := by ring
    linarith
  have w966046 : 0 ≤ N * (β * T ^ ch) + w809109 * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹) := add_nonneg (by positivity) (mul_nonneg (by positivity) w262360)
  have w490760 : d * (8 * (N * (T ^ ch + 2)) * N ^ 3 * (N * (β * T ^ ch) + w809109 * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹))) ≤
      8 * (N * (T ^ (ch + 2) + 2)) * N ^ 3 * (N * (β * T ^ (ch + 2)) + 2000 * N * (N * (T ^ (ch + 2) + 2)) * Real.log (2 * (N * (T ^ (ch + 2) + 2)) / (T ^ (3 * cS + 30))⁻¹)) := by
    calc d * (8 * (N * (T ^ ch + 2)) * N ^ 3 * (N * (β * T ^ ch) + w809109 * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)))
        = (8 * N * N ^ 3) * (d * (T ^ ch + 2)) * (N * (β * T ^ ch) + w809109 * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)) := by ring
      _ ≤ (8 * N * N ^ 3) * (T ^ (ch + 2) + 2) * (N * (β * T ^ ch) + w809109 * N * (N * (T ^ ch + 2)) * Real.log (2 * (N * (T ^ ch + 2)) / (T ^ (3 * cS + 30))⁻¹)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdR (by positivity)) w966046
      _ ≤ (8 * N * N ^ 3) * (T ^ (ch + 2) + 2) * (N * (β * T ^ (ch + 2)) + 2000 * N * (N * (T ^ (ch + 2) + 2)) * Real.log (2 * (N * (T ^ (ch + 2) + 2)) / (T ^ (3 * cS + 30))⁻¹)) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
      _ = _ := by ring
  refine ⟨(div_le_div_of_nonneg_right w490760 (by positivity)).trans t1, t2, w823203, ?_, hX.trans w874698⟩
  have : 2 * ((N : ℝ) * (T ^ ch + 2)) ≤ 2 * (N * (T ^ (ch + 2) + 2)) := by gcongr
  exact this.trans w748634

end w883580.Field.v690086.w530294
