module

public import Mathlib

@[expose] public section

noncomputable section
namespace w883580

theorem w784230 {T β w856897 R : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ w856897) (w690640 : w856897 ≤ T) (hR : 1 ≤ R) :
    w856897 * (β * R) + 2000 * w856897 * (w856897 * (R + 2)) * Real.log (2 * (w856897 * (R + 2)) / (T ^ 200)⁻¹) ≤
      β * (36001 * T ^ 203 * R ^ 2) := by
  have w404670 : 0 < T := by linarith
  have hS : 0 < T ^ 200 := pow_pos w404670 200
  have hA : w856897 * (R + 2) ≤ 3 * T * R := by nlinarith
  have w671926 : 0 < w856897 * (R + 2) := by positivity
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
  have h2 : 2000 * w856897 * (w856897 * (R + 2)) * Real.log (2 * (w856897 * (R + 2)) / (T ^ 200)⁻¹) ≤
      2000 * T * (3 * T * R) * (6 * T ^ 201 * R) := by
    have w631487 : 2000 * w856897 * (w856897 * (R + 2)) ≤ 2000 * T * (3 * T * R) := by
      have := mul_le_mul w690640 hA w671926.le (by linarith)
      nlinarith
    exact mul_le_mul w631487 w463900 w823810 (by positivity)
  have h3 : w856897 * (β * R) ≤ T * (β * R) := mul_le_mul_of_nonneg_right w690640 (by positivity)
  have h4 : T * (β * R) ≤ β * (T ^ 203 * R ^ 2) := by
    have w414016 : T ≤ T ^ 203 := by
      calc T = T ^ 1 := (pow_one T).symm
        _ ≤ T ^ 203 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have w181890 : R ≤ R ^ 2 := by nlinarith
    have := mul_le_mul w414016 w181890 (by linarith) (by positivity)
    nlinarith
  have h5 : 2000 * T * (3 * T * R) * (6 * T ^ 201 * R) ≤ β * (36000 * T ^ 203 * R ^ 2) := by
    have e : 2000 * T * (3 * T * R) * (6 * T ^ 201 * R) = 36000 * T ^ 203 * R ^ 2 := by ring
    rw [e]
    have : 0 ≤ 36000 * T ^ 203 * R ^ 2 := by positivity
    nlinarith
  nlinarith

theorem w575579 {T β w856897 R Λ : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ w856897) (w690640 : w856897 ≤ T) (hR : 1 ≤ R)
    (hΛ : β * T ^ 810 * R ^ 3 ≤ Λ) :
    8 * (w856897 * (R + 2)) * w856897 ^ 3 * (w856897 * (β * R) + 2000 * w856897 * (w856897 * (R + 2)) *
      Real.log (2 * (w856897 * (R + 2)) / (T ^ 200)⁻¹)) / ((T ^ 200)⁻¹) ^ 3 ≤ Λ := by
  have w404670 : 0 < T := by linarith
  have hA : w856897 * (R + 2) ≤ 3 * T * R := by nlinarith
  have w660186 := w784230 hT hβ hN1 w690640 hR
  have w360284 : w856897 ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by linarith) w690640 3
  rw [div_eq_mul_inv, inv_pow, inv_inv]
  have w096747 : 0 ≤ w856897 * (β * R) + 2000 * w856897 * (w856897 * (R + 2)) *
      Real.log (2 * (w856897 * (R + 2)) / (T ^ 200)⁻¹) := by
    have : 0 ≤ Real.log (2 * (w856897 * (R + 2)) / (T ^ 200)⁻¹) := by
      rw [div_inv_eq_mul]
      apply Real.log_nonneg
      have : 1 ≤ T ^ 200 := one_le_pow₀ (by linarith)
      have h1 : 1 ≤ w856897 * (R + 2) := by nlinarith
      nlinarith
    positivity
  have step : 8 * (w856897 * (R + 2)) * w856897 ^ 3 * (w856897 * (β * R) + 2000 * w856897 * (w856897 * (R + 2)) *
      Real.log (2 * (w856897 * (R + 2)) / (T ^ 200)⁻¹)) * (T ^ 200) ^ 3 ≤
      8 * (3 * T * R) * T ^ 3 * (β * (36001 * T ^ 203 * R ^ 2)) * (T ^ 200) ^ 3 := by
    gcongr
  refine step.trans (le_trans ?_ hΛ)
  have e : 8 * (3 * T * R) * T ^ 3 * (β * (36001 * T ^ 203 * R ^ 2)) * (T ^ 200) ^ 3 =
      864024 * (β * T ^ 807 * R ^ 3) := by ring
  have e2 : β * T ^ 810 * R ^ 3 = T ^ 3 * (β * T ^ 807 * R ^ 3) := by ring
  rw [e, e2]
  have h3 : (864024 : ℝ) ≤ T ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3
    norm_num at this
    linarith
  have : 0 ≤ β * T ^ 807 * R ^ 3 := by positivity
  nlinarith

theorem w423765 {T : ℝ} (hT : 0 < T) : (T ^ 190)⁻¹ = T ^ 10 * (T ^ 200)⁻¹ := by
  have : T ^ 200 = T ^ 190 * T ^ 10 := by ring
  rw [this, mul_inv]
  field_simp

theorem w082998 {T : ℝ} (hT : 100 ≤ T) {k : ℕ} (hk : 3 ≤ k) : (864024 : ℝ) ≤ T ^ k := by
  have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3
  have hk' : T ^ 3 ≤ T ^ k := pow_le_pow_right₀ (by linarith) hk
  norm_num at h3
  linarith

theorem w883553 {T w856897 : ℝ} (hT : 100 ≤ T) (w690640 : w856897 ≤ T) :
    w856897 * (T ^ 200)⁻¹ + (T ^ 200)⁻¹ ≤ (T ^ 190)⁻¹ ∧ (T ^ 190)⁻¹ < 1 := by
  have w404670 : 0 < T := by linarith
  have hu : 0 < (T ^ 200)⁻¹ := by positivity
  have w754179 := w082998 hT (k := 10) (by norm_num)
  rw [w423765 w404670]
  refine ⟨?_, ?_⟩
  · have : w856897 * (T ^ 200)⁻¹ ≤ T * (T ^ 200)⁻¹ := mul_le_mul_of_nonneg_right w690640 hu.le
    have h1 : T + 1 ≤ T ^ 10 := by
      have w004267 := w082998 hT (k := 9) (by norm_num)
      have e : T ^ 10 = T * T ^ 9 := by ring
      rw [e]
      nlinarith
    nlinarith
  · rw [← w423765 w404670]
    apply inv_lt_one_of_one_lt₀
    have := w082998 hT (k := 190) (by norm_num)
    linarith

theorem w107393 {T β w056814 w856897 : ℝ} (hT : 100 ≤ T) (w595136 : 0 ≤ w856897) (w690640 : w856897 ≤ T) (hβ : T ^ 200 ≤ β)
    (w106705 : w056814 ≤ β * T ^ 2) :
    41 * w856897 * (T ^ 200)⁻¹ + (T ^ 200)⁻¹ ≤ 1 ∧
    4 * (w056814 * (41 * w856897 * (T ^ 200)⁻¹ + (T ^ 200)⁻¹)) + 2 * w056814 / T ^ 200 + 4 +
      w056814 * (41 * w856897 * (T ^ 200)⁻¹ + (T ^ 200)⁻¹) ≤ β * (T ^ 190)⁻¹ := by
  have w404670 : 0 < T := by linarith
  have hS : 0 < T ^ 200 := pow_pos w404670 200
  have hu : 0 < (T ^ 200)⁻¹ := by positivity
  have w625383 : (T ^ 200)⁻¹ * T ^ 200 = 1 := inv_mul_cancel₀ hS.ne'
  have w814361 : 0 ≤ β := le_trans hS.le hβ
  have he : 41 * w856897 * (T ^ 200)⁻¹ + (T ^ 200)⁻¹ ≤ 42 * T * (T ^ 200)⁻¹ := by
    have : w856897 * (T ^ 200)⁻¹ ≤ T * (T ^ 200)⁻¹ := mul_le_mul_of_nonneg_right w690640 hu.le
    nlinarith
  have he0 : 0 ≤ 41 * w856897 * (T ^ 200)⁻¹ + (T ^ 200)⁻¹ := by positivity
  have w754179 := w082998 hT (k := 10) (by norm_num)
  have w828013 : T ^ 3 * (T ^ 200)⁻¹ ≤ T ^ 10 * (T ^ 200)⁻¹ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) hu.le
  refine ⟨?_, ?_⟩
  · have h1 : 42 * T ≤ T ^ 200 := by
      have : 42 * T ≤ T ^ 2 := by nlinarith
      have : T ^ 2 ≤ T ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    have := mul_le_mul_of_nonneg_right h1 hu.le
    rw [mul_inv_cancel₀ hS.ne'] at this
    linarith
  · rw [w423765 w404670, div_eq_mul_inv]
    have hA1 : w056814 * (41 * w856897 * (T ^ 200)⁻¹ + (T ^ 200)⁻¹) ≤ β * T ^ 2 * (42 * T * (T ^ 200)⁻¹) :=
      mul_le_mul w106705 he he0 (by positivity)
    have hA2 : 2 * w056814 * (T ^ 200)⁻¹ ≤ 2 * (β * T ^ 2) * (T ^ 200)⁻¹ := by gcongr
    have w427030 : (4 : ℝ) ≤ 4 * β * (T ^ 200)⁻¹ := by
      have := mul_le_mul_of_nonneg_right hβ hu.le
      rw [mul_inv_cancel₀ hS.ne'] at this
      linarith
    have w724196 : 210 * T ^ 3 + 2 * T ^ 2 + 4 ≤ T ^ 10 := by
      have h7 := w082998 hT (k := 7) (by norm_num)
      have e : T ^ 10 = T ^ 7 * T ^ 3 := by ring
      have h23 : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h13 : 1 ≤ T ^ 3 := one_le_pow₀ (by linarith)
      rw [e]
      nlinarith
    have hfin := mul_le_mul_of_nonneg_left w724196 (by positivity : 0 ≤ β * (T ^ 200)⁻¹)
    have e1 : β * T ^ 2 * (42 * T * (T ^ 200)⁻¹) = 42 * (β * (T ^ 200)⁻¹) * T ^ 3 := by ring
    rw [e1] at hA1
    nlinarith

theorem w890039 {T e τ : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1000 ≤ c) (he0 : 0 < e) (he : e ≤ (T ^ c)⁻¹)
    (hτ : τ ≤ (e / T) ^ 4) : τ ≤ (T ^ 1000)⁻¹ := by
  have w857782 : 1 ≤ T := by linarith
  have hc1 : (T ^ c)⁻¹ ≤ (T ^ 1000)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 hc)
  have h1 : (T ^ 1000)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ w857782)
  have he1 : e ≤ 1 := by linarith
  have hd : e / T ≤ e := div_le_self he0.le w857782
  have h4 : (e / T) ^ 4 ≤ e ^ 4 := pow_le_pow_left₀ (by positivity) hd 4
  have h5 : e ^ 4 ≤ e := pow_le_of_le_one he0.le he1 (by norm_num)
  linarith

theorem w108859 {T k w340002 w625294 : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1000 ≤ c) (hk : k ≤ T ^ 61)
    (w307765 : 0 < w340002) (w314142 : w340002 * T ^ c ≤ w625294) : (k + 2) * w340002 / w625294 ≤ 3 * (T ^ 939)⁻¹ := by
  have w404670 : 0 < T := by linarith
  have w857782 : 1 ≤ T := by linarith
  have hc' : T ^ 1000 ≤ T ^ c := pow_le_pow_right₀ w857782 hc
  have w595136 : 0 < w625294 := lt_of_lt_of_le (by positivity) w314142
  rw [div_le_iff₀ w595136]
  have w573381 : (T ^ 939)⁻¹ * T ^ 939 = 1 := inv_mul_cancel₀ (by positivity)
  have hN' : w340002 * (T ^ 939 * T ^ 61) ≤ w625294 := by
    have : T ^ 1000 = T ^ 939 * T ^ 61 := by ring
    rw [← this]
    exact le_trans (mul_le_mul_of_nonneg_left hc' w307765.le) w314142
  have w961853 : 0 ≤ (T ^ 939)⁻¹ := by positivity
  have h1 := mul_le_mul_of_nonneg_left hN' w961853
  have e : (T ^ 939)⁻¹ * (w340002 * (T ^ 939 * T ^ 61)) = w340002 * T ^ 61 := by
    calc (T ^ 939)⁻¹ * (w340002 * (T ^ 939 * T ^ 61)) = ((T ^ 939)⁻¹ * T ^ 939) * (w340002 * T ^ 61) := by ring
      _ = w340002 * T ^ 61 := by rw [w573381, one_mul]
  rw [e] at h1
  have h2 : k + 2 ≤ 3 * T ^ 61 := by
    have : 1 ≤ T ^ 61 := one_le_pow₀ w857782
    linarith
  have := mul_le_mul_of_nonneg_right h2 w307765.le
  nlinarith

theorem w017640 {T τ w : ℝ} (hT : 100 ≤ T) (w551961 : 0 ≤ τ) (hτ : τ ≤ (T ^ 1000)⁻¹) (hw : w ≤ 3 * (T ^ 939)⁻¹) :
    τ / 4 + (τ / 4 + w) ≤ (T ^ (4 * 200 + 4))⁻¹ := by
  have w404670 : 0 < T := by linarith
  have w857782 : 1 ≤ T := by linarith
  have h1 : (T ^ 1000)⁻¹ ≤ (T ^ 939)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by norm_num))
  have h2 : 4 * (T ^ 939)⁻¹ ≤ (T ^ (4 * 200 + 4))⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have e : T ^ 939 = T ^ 135 * T ^ (4 * 200 + 4) := by ring
    rw [e, mul_comm (T ^ 135), ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    have := w082998 hT (k := 135) (by norm_num)
    linarith
  linarith

theorem w592524 {T w369169 w208879 G w340002 w625294 : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1000 ≤ c) (hP0 : 0 ≤ w369169)
    (w768970 : w369169 ≤ w208879) (hG : 1 ≤ G) (w538395 : w208879 * G ≤ w340002) (w314142 : w340002 * T ^ c ≤ w625294) : w369169 / w625294 ≤ (T ^ 1000)⁻¹ := by
  have w857782 : 1 ≤ T := by linarith
  have w597482 : 0 ≤ w208879 := le_trans hP0 w768970
  have hc' : T ^ 1000 ≤ T ^ c := pow_le_pow_right₀ w857782 hc
  have hS : 0 < T ^ 1000 := by positivity
  have hN : w369169 * T ^ 1000 ≤ w625294 := by
    have a1 : w369169 * T ^ 1000 ≤ w208879 * T ^ c := mul_le_mul w768970 hc' hS.le w597482
    have a2 : w208879 ≤ w340002 := le_trans (le_mul_of_one_le_right w597482 hG) w538395
    have a3 : w208879 * T ^ c ≤ w340002 * T ^ c := mul_le_mul_of_nonneg_right a2 (by positivity)
    linarith
  rcases hP0.lt_or_eq with hP | hP
  · have w595136 : 0 < w625294 := lt_of_lt_of_le (by positivity) hN
    rw [div_le_iff₀ w595136, ← div_eq_inv_mul, le_div_iff₀ hS]
    linarith
  · rw [← hP, zero_div]
    positivity

theorem w179706 {T β Λ : ℝ} {cH : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hΛ : (β * T) ^ (3 * cH + 1000) ≤ Λ) :
    β * T ^ 810 * (T ^ cH) ^ 3 ≤ Λ := by
  have w857782 : 1 ≤ T := by linarith
  refine le_trans ?_ hΛ
  rw [mul_pow, ← pow_mul]
  have h1 : β ≤ β ^ (3 * cH + 1000) := by
    calc β = β ^ 1 := (pow_one β).symm
      _ ≤ β ^ (3 * cH + 1000) := pow_le_pow_right₀ hβ (by omega)
  have h2 : T ^ 810 * T ^ (cH * 3) ≤ T ^ (3 * cH + 1000) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ w857782 (by omega)
  have : 0 ≤ T ^ 810 * T ^ (cH * 3) := by positivity
  calc β * T ^ 810 * T ^ (cH * 3) = β * (T ^ 810 * T ^ (cH * 3)) := by ring
    _ ≤ β ^ (3 * cH + 1000) * T ^ (3 * cH + 1000) := mul_le_mul h1 h2 this (by positivity)

theorem w119958 {T β w056814 : ℝ} {cH : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (w847779 : 0 ≤ w056814) (w106705 : w056814 ≤ β * T ^ 2) :
    w056814 * (β * (36001 * T ^ 203 * (T ^ cH) ^ 2)) ≤ (β * T) ^ (3 * cH + 1000) := by
  have w857782 : 1 ≤ T := by linarith
  have h0 : 0 ≤ β * (36001 * T ^ 203 * (T ^ cH) ^ 2) := by positivity
  refine le_trans (mul_le_mul_of_nonneg_right w106705 h0) ?_
  rw [mul_pow, ← pow_mul]
  have h1 : β ^ 2 ≤ β ^ (3 * cH + 1000) := pow_le_pow_right₀ hβ (by omega)
  have h5 := w082998 hT (k := 5) (by norm_num)
  have h2 : 36001 * T ^ 205 * T ^ (cH * 2) ≤ T ^ (3 * cH + 1000) := by
    have e : T ^ (3 * cH + 1000) = T ^ 5 * T ^ 205 * T ^ (cH * 2) * T ^ (cH + 790) := by
      rw [← pow_add, ← pow_add, ← pow_add, show 5 + 205 + cH * 2 + (cH + 790) = 3 * cH + 1000 by omega]
    rw [e]
    have a : 1 ≤ T ^ (cH + 790) := one_le_pow₀ w857782
    have b : 0 ≤ T ^ 205 * T ^ (cH * 2) := by positivity
    have c2 : 36001 * (T ^ 205 * T ^ (cH * 2)) ≤ T ^ 5 * (T ^ 205 * T ^ (cH * 2)) :=
      mul_le_mul_of_nonneg_right (by linarith) b
    have w915672 : T ^ 5 * (T ^ 205 * T ^ (cH * 2)) ≤ T ^ 5 * (T ^ 205 * T ^ (cH * 2)) * T ^ (cH + 790) :=
      le_mul_of_one_le_right (by positivity) a
    calc 36001 * T ^ 205 * T ^ (cH * 2) = 36001 * (T ^ 205 * T ^ (cH * 2)) := by ring
      _ ≤ _ := c2.trans w915672
      _ = T ^ 5 * T ^ 205 * T ^ (cH * 2) * T ^ (cH + 790) := by ring
  have e2 : β * T ^ 2 * (β * (36001 * T ^ 203 * T ^ (cH * 2))) = β ^ 2 * (36001 * T ^ 205 * T ^ (cH * 2)) := by
    ring
  rw [e2]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

end w883580
