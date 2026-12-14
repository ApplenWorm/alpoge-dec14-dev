module

public import P.M52190

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580.w481519
open w357961 w903466 w357961.w080701


theorem w044622 {T β B τ w208879 X : ℝ} {ch cS E : ℕ} (hT : 100 ≤ T) (w195375 : 1 ≤ β) (hB : B = β * T)
    (hτ : β⁻¹ ≤ τ) (w515559 : 1 ≤ w208879) (hE : 41 * ch + 120 * cS + 1759 ≤ E) (w168011 : w208879 * B ^ E ≤ X) :
    w208879 * (β * T ^ 3) ^ cS ≤ X ∧ w208879 * B ^ ch ≤ X ∧
      4 * w208879 ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * X ∧ 10 * w208879 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * X := by
  have w404670 : (0:ℝ) < T := by linarith
  have w857782 : (1:ℝ) ≤ T := by linarith
  have w414347 : (0:ℝ) < w208879 := by linarith
  have w703352 : T ≤ B := hB ▸ le_mul_of_one_le_left w404670.le w195375
  have w850534 : β ≤ B := hB ▸ le_mul_of_one_le_right (by linarith) w857782
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have w784176 : ∀ a b : ℕ, a ≤ b → B ^ a ≤ B ^ b := fun a b hab => pow_le_pow_right₀ hB1 hab
  have w022671 : ∀ a : ℕ, T ^ a ≤ B ^ a := fun a => pow_le_pow_left₀ w404670.le w703352 a
  have hm : ∀ a : ℕ, a ≤ E → w208879 * B ^ a ≤ X := fun a ha =>
    le_trans (mul_le_mul_of_nonneg_left (w784176 a E ha) w414347.le) w168011
  have w966046 : 0 ≤ X := le_trans (by positivity) w168011
  refine ⟨?_, hm ch (by omega), ?_, ?_⟩
  · have h3 : β * T ^ 3 ≤ B ^ 3 := by
      rw [hB, mul_pow]
      have : β ≤ β ^ 3 := by
        calc β = β * 1 * 1 := by ring
          _ ≤ β * β * β := by gcongr
          _ = β ^ 3 := by ring
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have h4 : (β * T ^ 3) ^ cS ≤ B ^ (3 * cS) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h3 cS
    exact le_trans (mul_le_mul_of_nonneg_left h4 w414347.le) (hm _ (by omega))
  · rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h5 : 4 * T ^ (4 * (3 * cS + 30) + 4) ≤ B ^ (4 * (3 * cS + 30) + 4 + 1) := by
      calc 4 * T ^ (4 * (3 * cS + 30) + 4) ≤ B * B ^ (4 * (3 * cS + 30) + 4) :=
            mul_le_mul (by linarith) (w022671 _) (by positivity) hB0.le
        _ = B ^ (4 * (3 * cS + 30) + 4 + 1) := (pow_succ' B _).symm
    calc 4 * w208879 * T ^ (4 * (3 * cS + 30) + 4) = w208879 * (4 * T ^ (4 * (3 * cS + 30) + 4)) := by ring
      _ ≤ w208879 * B ^ (4 * (3 * cS + 30) + 4 + 1) := mul_le_mul_of_nonneg_left h5 w414347.le
      _ ≤ X := hm _ (by omega)
  · have w159613 : (B ^ (12 * cS + 130))⁻¹ ≤ min τ (T ^ (12 * cS + 130))⁻¹ := by
      apply le_min
      · refine le_trans ?_ hτ
        apply inv_anti₀ (by linarith)
        exact le_trans w850534 (by simpa using w784176 1 (12 * cS + 130) (by omega))
      · exact inv_anti₀ (by positivity) (w022671 _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right w159613 w966046)
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h5 : 10 * B ^ (12 * cS + 130) ≤ B ^ (12 * cS + 130 + 1) := by
      calc 10 * B ^ (12 * cS + 130) ≤ B * B ^ (12 * cS + 130) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = B ^ (12 * cS + 130 + 1) := (pow_succ' B _).symm
    calc 10 * w208879 * B ^ (12 * cS + 130) = w208879 * (10 * B ^ (12 * cS + 130)) := by ring
      _ ≤ w208879 * B ^ (12 * cS + 130 + 1) := mul_le_mul_of_nonneg_left h5 w414347.le
      _ ≤ X := hm _ (by omega)

theorem w831194 {T P Q D U H : ℝ} {cS : ℕ} (hT : 100 ≤ T) (hP : P ≤ T)
    (hD1 : 1 ≤ D) (w152520 : 0 ≤ H) (hH : H ≤ 2 * T ^ 40)
    (w826361 : D * T ^ (12 * cS + 262) ≤ 2 * Q) (w623420 : Q ≤ 2 * U * T ^ 40) (w639430 : U * T ^ 40 ≤ Q) :
    P * H * D * T ^ 41 ≤ Q ∧ D * H ^ 2 * (T ^ 3) ^ cS ≤ U ∧
      4 * P * (D * H ^ 2) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * U ∧ D * H ^ 2 ≤ U ∧ U ≤ Q := by
  have w404670 : (0:ℝ) < T := by linarith
  have w857782 : (1:ℝ) ≤ T := by linarith
  have hD0 : (0:ℝ) ≤ D := by linarith
  have w462571 : ∀ a b : ℕ, a ≤ b → T ^ a ≤ T ^ b := fun a b hab => pow_le_pow_right₀ w857782 hab
  have w462345 : (0:ℝ) < T ^ 40 := pow_pos w404670 _
  have hsq : H ^ 2 ≤ 4 * T ^ 80 := by
    have e : 4 * T ^ 80 = (2 * T ^ 40) ^ 2 := by rw [mul_pow, ← pow_mul]; norm_num
    rw [e]; exact pow_le_pow_left₀ w152520 hH 2
  have w036682 : D * T ^ (12 * cS + 222) ≤ 4 * U := by
    have h1 : D * T ^ (12 * cS + 262) ≤ 4 * U * T ^ 40 := by linarith
    have hsplit : T ^ (12 * cS + 262) = T ^ (12 * cS + 222) * T ^ 40 := by
      rw [← pow_add]
    rw [hsplit, ← mul_assoc] at h1
    exact le_of_mul_le_mul_right h1 w462345
  have w416294 : 0 ≤ U := by
    have : 0 ≤ D * T ^ (12 * cS + 222) := by positivity
    linarith
  have w970510 : U ≤ Q := by
    have : U * 1 ≤ U * T ^ 40 := mul_le_mul_of_nonneg_left (one_le_pow₀ w857782) w416294
    linarith
  have ha : P * H * D * T ^ 41 ≤ Q := by
    have h1 : P * H ≤ T * (2 * T ^ 40) := mul_le_mul hP hH w152520 w404670.le
    have h2 : P * H * D * T ^ 41 ≤ T * (2 * T ^ 40) * D * T ^ 41 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hD0) (by positivity)
    have h3 : 4 * T ^ 82 ≤ T ^ (12 * cS + 262) := by
      have e : T ^ (12 * cS + 262) = T ^ 82 * T ^ (12 * cS + 180) := by rw [← pow_add]; exact congrArg _ (by omega)
      rw [e]
      have : (4:ℝ) ≤ T ^ (12 * cS + 180) := le_trans (by linarith : (4:ℝ) ≤ T) (by simpa using w462571 1 (12 * cS + 180) (by omega))
      have := mul_le_mul_of_nonneg_left this (pow_pos w404670 82).le
      linarith
    have h4 : D * (4 * T ^ 82) ≤ D * T ^ (12 * cS + 262) := mul_le_mul_of_nonneg_left h3 hD0
    have e : T * (2 * T ^ 40) * D * T ^ 41 = 2 * (D * T ^ 82) := by ring
    linarith
  have hb : D * H ^ 2 * (T ^ 3) ^ cS ≤ U := by
    rw [← pow_mul]
    have h1 : D * H ^ 2 * T ^ (3 * cS) ≤ D * (4 * T ^ 80) * T ^ (3 * cS) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hD0) (by positivity)
    have w306891 : 16 * T ^ (80 + 3 * cS) ≤ T ^ (12 * cS + 222) := by
      have e : T ^ (12 * cS + 222) = T ^ (80 + 3 * cS) * T ^ (9 * cS + 142) := by rw [← pow_add]; exact congrArg _ (by omega)
      rw [e]
      have : (16:ℝ) ≤ T ^ (9 * cS + 142) := le_trans (by linarith : (16:ℝ) ≤ T) (by simpa using w462571 1 (9 * cS + 142) (by omega))
      have := mul_le_mul_of_nonneg_left this (pow_pos w404670 (80 + 3 * cS)).le
      linarith
    have h2 : D * (16 * T ^ (80 + 3 * cS)) ≤ D * T ^ (12 * cS + 222) := mul_le_mul_of_nonneg_left w306891 hD0
    have e : D * (4 * T ^ 80) * T ^ (3 * cS) = 4 * (D * T ^ (80 + 3 * cS)) := by rw [pow_add]; ring
    have e2 : D * (16 * T ^ (80 + 3 * cS)) = 16 * (D * T ^ (80 + 3 * cS)) := by ring
    linarith
  have hc : 4 * P * (D * H ^ 2) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * U := by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h1 : 4 * P * (D * H ^ 2) ≤ 4 * T * (D * (4 * T ^ 80)) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hsq hD0) (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_pos w404670 (4 * (3 * cS + 30) + 4)).le
    have w008945 : 64 * T ^ (12 * cS + 205) ≤ T ^ (12 * cS + 222) := by
      have e : T ^ (12 * cS + 222) = T ^ (12 * cS + 205) * T ^ 17 := by rw [← pow_add]
      rw [e]
      have : (64:ℝ) ≤ T ^ 17 := le_trans (by linarith : (64:ℝ) ≤ T) (by simpa using w462571 1 17 (by omega))
      have := mul_le_mul_of_nonneg_left this (pow_pos w404670 (12 * cS + 205)).le
      linarith
    have h3 : D * (64 * T ^ (12 * cS + 205)) ≤ D * T ^ (12 * cS + 222) := mul_le_mul_of_nonneg_left w008945 hD0
    have e : 4 * T * (D * (4 * T ^ 80)) * T ^ (4 * (3 * cS + 30) + 4) = 16 * (D * T ^ (12 * cS + 205)) := by
      rw [show 4 * (3 * cS + 30) + 4 = 12 * cS + 124 by ring, show 12 * cS + 205 = 12 * cS + 124 + 81 by ring]; ring
    have e2 : D * (64 * T ^ (12 * cS + 205)) = 64 * (D * T ^ (12 * cS + 205)) := by ring
    linarith
  have hd : D * H ^ 2 ≤ U := by
    have : D * H ^ 2 * 1 ≤ D * H ^ 2 * (T ^ 3) ^ cS :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ (one_le_pow₀ w857782)) (by positivity)
    linarith
  exact ⟨ha, hb, hc, hd, w970510⟩

theorem w192945 {T β w208879 τ P : ℝ} {ch cS q h : ℕ} (hT : 100 ≤ T)
    (hβ : T ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000) ≤ β) (w515559 : 1 ≤ w208879)
    (hq : w208879 * (β * T) ^ (20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000) ≤ q)
    (w142431 : Real.log q ≤ T) (w165080 : 1 ≤ P) (hP : P ≤ T) (hτ : β⁻¹ ≤ τ)
    (w420040 : T ^ 40 ≤ h) (w004599 : (h : ℝ) ≤ 2 * T ^ 40) :
    ∃ w026565 w076694 : ℕ, 1 ≤ w026565 ∧ 1 ≤ w076694 ∧ (w076694 : ℝ) * T ^ 40 ≤ q ∧ (q : ℝ) ≤ 2 * w026565 * T ^ (12 * cS + 262) ∧
      P * h * w026565 * T ^ 41 ≤ q ∧
      w208879 * (β * T ^ 3) ^ cS ≤ ((w026565 * h ^ 2 : ℕ) : ℝ) ∧ ((w026565 * h ^ 2 : ℕ) : ℝ) * (T ^ 3) ^ cS ≤ w076694 ∧
      4 * P * ((w026565 * h ^ 2 : ℕ) : ℝ) ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * w076694 ∧
      4 * w208879 ≤ (T ^ (4 * (3 * cS + 30) + 4))⁻¹ * ((w026565 * h ^ 2 : ℕ) : ℝ) ∧
      w208879 * (β * T) ^ ch ≤ (w076694 : ℝ) ∧ (w076694 : ℝ) ≤ Real.exp T ∧
      w208879 * (β * T) ^ ch ≤ ((w026565 * h ^ 2 : ℕ) : ℝ) ∧ ((w026565 * h ^ 2 : ℕ) : ℝ) ≤ Real.exp T ∧
      10 * w208879 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * w076694 ∧
      10 * w208879 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * ((w026565 * h ^ 2 : ℕ) : ℝ) ∧
      10 * w208879 ≤ min τ (T ^ (12 * cS + 130))⁻¹ * q ∧
      Real.log w076694 ≤ T ∧ Real.log ((w026565 * h ^ 2 : ℕ) : ℝ) ≤ T := by
  have w404670 : (0:ℝ) < T := by linarith
  have w857782 : (1:ℝ) ≤ T := by linarith
  have w414347 : (0:ℝ) < w208879 := by linarith
  have hC : 20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000 =
      (12 * cS + 262) + 41 + (41 * ch + 120 * cS + 1759) := by omega
  rw [hC] at hβ hq
  set k := 12 * cS + 262 with hk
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
  have w462345 : 0 < T ^ 40 := pow_pos w404670 _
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
  set w076694 := ⌊Q / T ^ 40⌋₊ with w127002
  have w415825 : 1 ≤ Q / T ^ k := by rw [le_div_iff₀ w630199]; nlinarith
  have hD1 : Q / T ^ k ≤ w026565 := Nat.le_ceil _
  have w750152 : (w026565 : ℝ) < Q / T ^ k + 1 := Nat.ceil_lt_add_one (by positivity)
  have w838079 : Q ≤ w026565 * T ^ k := by rw [div_le_iff₀ w630199] at hD1; linarith
  have w826361 : (w026565 : ℝ) * T ^ k ≤ 2 * Q := by
    have : (w026565 : ℝ) ≤ 2 * (Q / T ^ k) := by linarith
    calc (w026565 : ℝ) * T ^ k ≤ 2 * (Q / T ^ k) * T ^ k := by gcongr
      _ = 2 * Q := by field_simp
  have w634781 : T ^ 40 * T ^ 2 ≤ T ^ k * T ^ 41 := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ w857782 (by omega)
  have w988565 : 2 ≤ Q / T ^ 40 := by
    rw [le_div_iff₀ w462345]
    have : 2 * T ^ 40 ≤ T ^ 40 * T ^ 2 := by nlinarith [one_le_pow₀ (n := 2) w857782]
    linarith
  have w721042 : (w076694 : ℝ) ≤ Q / T ^ 40 := Nat.floor_le (by positivity)
  have w315701 : Q / T ^ 40 < w076694 + 1 := Nat.lt_floor_add_one _
  have w639430 : (w076694 : ℝ) * T ^ 40 ≤ Q := by rw [le_div_iff₀ w462345] at w721042; linarith
  have w623420 : Q ≤ 2 * w076694 * T ^ 40 := by
    have : Q / T ^ 40 ≤ 2 * w076694 := by linarith
    rw [div_le_iff₀ w462345] at this; linarith
  have w750035 : (1 : ℝ) ≤ w026565 := by linarith
  have w882280 : (1 : ℝ) ≤ w076694 := by linarith
  have hD0 : (0:ℝ) < w026565 := by linarith
  have w767044 : (0 : ℝ) ≤ h := by positivity
  have w201966 : (1 : ℝ) ≤ T ^ 80 := one_le_pow₀ w857782
  have w896916 : T ^ 80 ≤ (h : ℝ) ^ 2 := by
    have e : T ^ 80 = (T ^ 40) ^ 2 := by rw [← pow_mul]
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
  have w944431 : (2 : ℝ) * T ^ 40 ≤ T ^ k * T ^ 41 := by
    have : (2 : ℝ) ≤ T ^ 2 := le_trans (by linarith : (2:ℝ) ≤ T) (by simpa using pow_le_pow_right₀ w857782 (show 1 ≤ 2 by omega))
    have := mul_le_mul_of_nonneg_left this w462345.le
    linarith
  have w123368 : w208879 * B ^ E ≤ w076694 := by
    have h1 : w208879 * B ^ E * (2 * T ^ 40) ≤ w208879 * B ^ E * (T ^ k * T ^ 41) := mul_le_mul_of_nonneg_left w944431 w881476
    have h2 : w208879 * B ^ E * (2 * T ^ 40) ≤ w076694 * (2 * T ^ 40) := by
      have e : w208879 * B ^ E * (T ^ k * T ^ 41) = w208879 * T ^ k * T ^ 41 * B ^ E := by ring
      have e2 : (w076694 : ℝ) * (2 * T ^ 40) = 2 * w076694 * T ^ 40 := by ring
      linarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  have w965036 : w208879 * B ^ E ≤ Q := by
    have h1 : (1 : ℝ) ≤ T ^ k * T ^ 41 := le_trans (by linarith [one_le_pow₀ (n := 40) w857782] : (1:ℝ) ≤ 2 * T ^ 40) w944431
    have := mul_le_mul_of_nonneg_left h1 w881476
    have e : w208879 * B ^ E * (T ^ k * T ^ 41) = w208879 * T ^ k * T ^ 41 * B ^ E := by ring
    linarith
  have hX : ((w026565 * h ^ 2 : ℕ) : ℝ) = w026565 * (h : ℝ) ^ 2 := by push_cast; ring
  have w525367 : 41 * ch + 120 * cS + 1759 ≤ E := le_of_eq hE.symm
  obtain ⟨a1, a2, a3, w560602⟩ := w044622 hT w195375 hB hτ w515559 w525367 w123368
  obtain ⟨w747348, w583709, w462446, w810668⟩ := w044622 hT w195375 hB hτ w515559 w525367 (le_trans w396822 w209457)
  obtain ⟨-, -, -, w905775⟩ := w044622 hT w195375 hB hτ w515559 w525367 w965036
  rw [hk] at w826361
  obtain ⟨u1, w780697, w991243, u4, w801816⟩ := w831194 (H := (h : ℝ)) hT hP w750035 w767044 w004599 w826361 w623420 w639430
  have w775879 : Q ≤ Real.exp T := (Real.log_le_iff_le_exp w307765).1 w142431
  have w416294 : (0 : ℝ) < w076694 := by linarith
  have w966046 : (0 : ℝ) < w026565 * (h : ℝ) ^ 2 := by linarith
  refine ⟨w026565, w076694, ?_⟩
  rw [hX]
  refine ⟨by exact_mod_cast w750035, by exact_mod_cast w882280, w639430, ?_, u1, w747348, w780697, w991243, w462446, a2, w801816.trans w775879, w583709,
    u4.trans (w801816.trans w775879), w560602, w810668, w905775, (Real.log_le_log w416294 w801816).trans w142431,
    (Real.log_le_log w966046 (u4.trans w801816)).trans w142431⟩
  have := mul_pos hD0 w630199
  linarith


end w883580.w481519
