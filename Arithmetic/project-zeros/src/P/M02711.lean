module

public import P.M83637
public import P.M47972

@[expose] public section

noncomputable section

namespace w920300.w614766.w355752

open w883580

theorem w433458 {v p T : ℝ} (w961853 : 0 < v) (w573381 : v ≤ 1 / 10) (w933533 : T * v ^ 2 = 1) (hp0 : 0 ≤ p)
    (hp : p ≤ 101 / 50 * v ^ 20) : w176568 p (4 * T) ≤ 4 * v ^ 9 := by
  have w685512 : 0 < v ^ 20 := pow_pos w961853 20
  have hv1 : v ≤ 1 := by linarith
  have w739633 : v ^ 20 ≤ v ^ 18 := pow_le_pow_of_le_one w961853.le hv1 (by norm_num)
  have w643135 : v ^ 18 ≤ 1 / 100 := by
    have h2 : v ^ 18 ≤ v ^ 2 := pow_le_pow_of_le_one w961853.le hv1 (by norm_num)
    nlinarith
  set p₀ : ℝ := 101 / 50 * v ^ 20 with hp₀
  have w185249 : 0 < p₀ := by positivity
  have w899677 : p₀ ≤ 2⁻¹ := by rw [hp₀]; norm_num; nlinarith
  have hmono : Real.binEntropy p ≤ Real.binEntropy p₀ :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, hp.trans w899677⟩ ⟨w185249.le, w899677⟩ hp
  have hb2 : (1 - p₀) * Real.log (1 - p₀)⁻¹ ≤ p₀ := w883580.w409189 (by linarith)
  have w427748 : Real.binEntropy p₀ = p₀ * Real.log p₀⁻¹ + (1 - p₀) * Real.log (1 - p₀)⁻¹ := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_def, Real.log_inv]
    ring
  have w165435 : Real.log v⁻¹ ≤ v⁻¹ := by
    have := Real.log_le_sub_one_of_pos (inv_pos.2 w961853); linarith
  have w463900 : Real.log p₀⁻¹ ≤ 20 * v⁻¹ := by
    have h1 : p₀⁻¹ ≤ (v ^ 20)⁻¹ := inv_anti₀ w685512 (by rw [hp₀]; linarith)
    calc Real.log p₀⁻¹ ≤ Real.log (v ^ 20)⁻¹ := Real.log_le_log (inv_pos.2 w185249) h1
      _ = 20 * Real.log v⁻¹ := by rw [← inv_pow, Real.log_pow]; norm_num
      _ ≤ 20 * v⁻¹ := by linarith
  have w920957 : v ^ 20 * v⁻¹ = v ^ 19 := by
    rw [show v ^ 20 = v ^ 19 * v by ring, mul_assoc, mul_inv_cancel₀ w961853.ne', mul_one]
  have w164070 : v ^ 19 ≤ v ^ 18 / 10 := by
    rw [show v ^ 19 = v ^ 18 * v by ring]; have := pow_pos w961853 18; nlinarith
  have w220495 : p₀ * Real.log p₀⁻¹ ≤ 101 / 50 * 20 * (v ^ 18 / 10) := by
    calc p₀ * Real.log p₀⁻¹ ≤ p₀ * (20 * v⁻¹) := mul_le_mul_of_nonneg_left w463900 w185249.le
      _ = 101 / 50 * 20 * (v ^ 20 * v⁻¹) := by rw [hp₀]; ring
      _ ≤ 101 / 50 * 20 * (v ^ 18 / 10) := by rw [w920957]; linarith
  have w404670 : 0 < T := by
    by_contra h
    push_neg at h
    nlinarith [pow_pos w961853 2]
  have w674706 : v ^ 20 * T = v ^ 18 := by
    rw [show v ^ 20 = v ^ 18 * v ^ 2 by ring, mul_assoc, mul_comm (v ^ 2) T, w933533, mul_one]
  have hpT : p * (4 * T) ≤ 101 / 50 * 4 * v ^ 18 := by
    calc p * (4 * T) ≤ p₀ * (4 * T) := mul_le_mul_of_nonneg_right hp (by linarith)
      _ = 101 / 50 * 4 * (v ^ 20 * T) := by rw [hp₀]; ring
      _ = 101 / 50 * 4 * v ^ 18 := by rw [w674706]
  have hsum : Real.binEntropy p + p * (4 * T) ≤ (4 * v ^ 9) ^ 2 := by
    rw [show (4 * v ^ 9) ^ 2 = 16 * v ^ 18 by ring]
    have w655040 : p₀ ≤ 101 / 50 * v ^ 18 := by rw [hp₀]; linarith
    linarith
  unfold w176568
  calc √(Real.binEntropy p + p * (4 * T)) ≤ √((4 * v ^ 9) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 4 * v ^ 9 := Real.sqrt_sq (by positivity)

theorem w494927 {T τ₀ τ e' o H : ℝ} (hT : 100 ≤ T) (w647906 : 0 ≤ τ₀) (w242663 : τ₀ ≤ (T ^ 10)⁻¹) (w551961 : 0 ≤ τ)
    (hτ : τ ≤ (T ^ 12)⁻¹) (he'0 : 0 ≤ e') (w681963 : e' ≤ ((4 * T) ^ 5)⁻¹) (ho : o ≤ (T ^ 5)⁻¹) (w152520 : 0 ≤ H)
    (hH : 2 * H ≤ T) :
    2 * ((50 * e' + (20 * e' + 20 * w176568 (2 * τ₀ + 2 * τ) (4 * T))) +
      √(2 * o + 2 * (50 * e' + (20 * e' + 20 * w176568 (2 * τ₀ + 2 * τ) (4 * T))) * √H)) ≤ (4 * T)⁻¹ := by
  set v : ℝ := (√T)⁻¹ with w826706
  have w941848 : 10 ≤ √T := by
    rw [show (10 : ℝ) = √(10 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have w961853 : 0 < v := inv_pos.2 (by linarith)
  have w573381 : v ≤ 1 / 10 := by rw [w826706, one_div]; exact inv_anti₀ (by norm_num) w941848
  have w291978 : v ^ 2 = T⁻¹ := by rw [w826706, inv_pow, Real.sq_sqrt (by linarith)]
  have w933533 : T * v ^ 2 = 1 := by rw [w291978]; exact mul_inv_cancel₀ (by linarith)
  have hTi : ∀ k : ℕ, (T ^ k)⁻¹ = v ^ (2 * k) := fun k => by rw [pow_mul, w291978, inv_pow]
  have w972157 : τ₀ ≤ v ^ 20 := w242663.trans_eq (hTi 10)
  have w509497 : τ ≤ v ^ 24 := hτ.trans_eq (hTi 12)
  have w330382 : o ≤ v ^ 10 := ho.trans_eq (hTi 5)
  have w877676 : e' ≤ v ^ 10 / 1000 := by
    have h5 : ((4 * T) ^ 5)⁻¹ = (T ^ 5)⁻¹ / 1024 := by rw [mul_pow, mul_inv]; ring
    have w406239 : 0 ≤ v ^ 10 := by positivity
    rw [h5, hTi 5] at w681963
    linarith
  have h4 : v ^ 4 ≤ 1 / 10000 := by
    have := pow_le_pow_left₀ w961853.le w573381 4; norm_num at this ⊢; linarith
  have hp : 2 * τ₀ + 2 * τ ≤ 101 / 50 * v ^ 20 := by
    have w777271 : v ^ 24 = v ^ 20 * v ^ 4 := by ring
    have : v ^ 24 ≤ v ^ 20 / 10000 := by rw [w777271]; have := pow_pos w961853 20; nlinarith
    linarith
  have hf := w433458 w961853 w573381 w933533 (by positivity) hp
  have w029106 : 0 ≤ w176568 (2 * τ₀ + 2 * τ) (4 * T) := Real.sqrt_nonneg _
  set E := 50 * e' + (20 * e' + 20 * w176568 (2 * τ₀ + 2 * τ) (4 * T)) with hE
  have w729677 : v ^ 10 ≤ v ^ 9 := pow_le_pow_of_le_one w961853.le (by linarith) (by norm_num)
  have w525367 : E ≤ 81 * v ^ 9 := by rw [hE]; linarith
  have w944985 : √H ≤ 3 / 4 * v⁻¹ := by
    have h1 : H ≤ (3 / 4 * v⁻¹) ^ 2 := by
      rw [mul_pow, inv_pow, w291978, inv_inv]; norm_num; linarith
    calc √H ≤ √((3 / 4 * v⁻¹) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 3 / 4 * v⁻¹ := Real.sqrt_sq (by positivity)
  have w160421 : v ^ 9 * v⁻¹ = v ^ 8 := by
    rw [show v ^ 9 = v ^ 8 * v by ring, mul_assoc, mul_inv_cancel₀ w961853.ne', mul_one]
  have w271495 : E * √H ≤ 243 / 4 * v ^ 8 := by
    calc E * √H ≤ 81 * v ^ 9 * (3 / 4 * v⁻¹) := mul_le_mul w525367 w944985 (Real.sqrt_nonneg _) (by positivity)
      _ = 243 / 4 * (v ^ 9 * v⁻¹) := by ring
      _ = 243 / 4 * v ^ 8 := by rw [w160421]
  have w036524 : v ^ 2 ≤ 1 / 100 := by nlinarith
  have w716489 : o ≤ v ^ 8 / 100 := by
    have : v ^ 10 = v ^ 8 * v ^ 2 := by ring
    have := pow_pos w961853 8
    nlinarith
  have hX : 2 * o + 2 * E * √H ≤ (221 / 20 * v ^ 4) ^ 2 := by
    rw [show (221 / 20 * v ^ 4) ^ 2 = 48841 / 400 * v ^ 8 by ring]
    nlinarith
  have w324854 : √(2 * o + 2 * E * √H) ≤ 221 / 20 * v ^ 4 :=
    (Real.sqrt_le_sqrt hX).trans_eq (Real.sqrt_sq (by positivity))
  have w216720 : (4 * T)⁻¹ = v ^ 2 / 4 := by rw [mul_inv, ← w291978]; ring
  rw [w216720]
  have h42 : v ^ 4 ≤ v ^ 2 / 100 := by
    have : v ^ 4 = v ^ 2 * v ^ 2 := by ring
    have := pow_pos w961853 2
    nlinarith
  have w599647 : v ^ 9 ≤ v ^ 2 / 10 ^ 6 := by
    have h7 : v ^ 7 ≤ (1 / 10) ^ 7 := pow_le_pow_left₀ w961853.le w573381 7
    have w979545 : v ^ 9 = v ^ 2 * v ^ 7 := by ring
    have := pow_pos w961853 2
    rw [w979545]; norm_num at h7 ⊢; nlinarith
  linarith

theorem w225752 {T τ₀ τ e' o H : ℝ} (c₁ : ℕ) (hT : 100 ≤ T) (w647906 : 0 ≤ τ₀)
    (w242663 : τ₀ ≤ (T ^ (8 * c₁ + 10))⁻¹) (w551961 : 0 ≤ τ) (hτ : τ ≤ (T ^ (8 * c₁ + 10))⁻¹) (he'0 : 0 ≤ e')
    (w681963 : e' ≤ ((4 * T) ^ (2 * c₁ + 2 + 1))⁻¹) (ho : o ≤ (T ^ (2 * c₁ + 2))⁻¹) (w152520 : 0 ≤ H)
    (hH : 2 * H ≤ T) :
    2 * ((50 * e' + (20 * e' + 20 * w176568 (2 * τ₀ + 2 * τ) (4 * T))) +
      √(2 * o + 2 * (50 * e' + (20 * e' + 20 * w176568 (2 * τ₀ + 2 * τ) (4 * T))) * √H)) ≤ (T ^ c₁)⁻¹ := by
  set v : ℝ := (√T)⁻¹ with w826706
  have w941848 : 10 ≤ √T := by
    rw [show (10 : ℝ) = √(10 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have w961853 : 0 < v := inv_pos.2 (by linarith)
  have w573381 : v ≤ 1 / 10 := by rw [w826706, one_div]; exact inv_anti₀ (by norm_num) w941848
  have hv1 : v ≤ 1 := by linarith
  have w291978 : v ^ 2 = T⁻¹ := by rw [w826706, inv_pow, Real.sq_sqrt (by linarith)]
  have hTi : ∀ k : ℕ, (T ^ k)⁻¹ = v ^ (2 * k) := fun k => by rw [pow_mul, w291978, inv_pow]
  set A : ℝ := v ^ (2 * c₁) with hA
  have w671926 : 0 < A := by positivity
  have hA1 : A ≤ 1 := pow_le_one₀ w961853.le hv1
  have hj : (T ^ (8 * c₁ + 10))⁻¹ = A ^ 8 * v ^ 20 := by rw [hTi, hA]; ring
  have w330382 : o ≤ A ^ 2 * v ^ 4 := ho.trans_eq (by rw [hTi, hA]; ring)
  have w877676 : e' ≤ A ^ 2 * v ^ 6 := by
    have h1 : ((4 * T) ^ (2 * c₁ + 2 + 1))⁻¹ ≤ (T ^ (2 * c₁ + 2 + 1))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) (by linarith) _)
    exact w681963.trans (h1.trans_eq (by rw [hTi, hA]; ring))
  set p := 2 * τ₀ + 2 * τ with w218842
  have hp0 : 0 ≤ p := by positivity
  have hp : p ≤ 4 * (A ^ 8 * v ^ 20) := by rw [w218842]; linarith [w242663.trans_eq hj, hτ.trans_eq hj]
  have w503594 : v ^ 8 ≤ 1 / 10 ^ 8 := by
    have := pow_le_pow_left₀ w961853.le w573381 8; norm_num at this ⊢; linarith
  have w406239 : v ^ 10 ≤ 1 / 10 ^ 10 := by
    have := pow_le_pow_left₀ w961853.le w573381 10; norm_num at this ⊢; linarith
  have w848249 : A ^ 4 ≤ 1 := pow_le_one₀ w671926.le hA1
  have w808654 : A ^ 8 ≤ A ^ 4 := pow_le_pow_of_le_one w671926.le hA1 (by norm_num)
  have hX2 : A ^ 8 * v ^ 20 ≤ A ^ 4 * v ^ 10 / 10 ^ 10 := by
    calc A ^ 8 * v ^ 20 = (A ^ 4 * v ^ 10) * (A ^ 4 * v ^ 10) := by ring
      _ ≤ (A ^ 4 * v ^ 10) * (1 * (1 / 10 ^ 10)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul w848249 w406239 (by positivity) (by norm_num)) (by positivity)
      _ = A ^ 4 * v ^ 10 / 10 ^ 10 := by ring
  have hX1 : A ^ 8 * v ^ 18 ≤ A ^ 4 * v ^ 10 / 10 ^ 8 := by
    calc A ^ 8 * v ^ 18 = (A ^ 4 * v ^ 10) * (A ^ 4 * v ^ 8) := by ring
      _ ≤ (A ^ 4 * v ^ 10) * (1 * (1 / 10 ^ 8)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul w848249 w503594 (by positivity) (by norm_num)) (by positivity)
      _ = A ^ 4 * v ^ 10 / 10 ^ 8 := by ring
  have hAv : 0 ≤ A ^ 4 * v ^ 10 := by positivity
  have hp1 : p < 1 := by
    have : A ^ 4 * v ^ 10 ≤ 1 / 10 ^ 10 := by
      calc A ^ 4 * v ^ 10 ≤ 1 * (1 / 10 ^ 10) := mul_le_mul w848249 w406239 (by positivity) (by norm_num)
        _ = _ := one_mul _
    norm_num at this hX2 ⊢
    linarith
  have w217862 : √p ≤ 2 * (A ^ 4 * v ^ 10) := by
    calc √p ≤ √((2 * (A ^ 4 * v ^ 10)) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [show (2 * (A ^ 4 * v ^ 10)) ^ 2 = 4 * (A ^ 8 * v ^ 20) by ring]; exact hp)
      _ = 2 * (A ^ 4 * v ^ 10) := Real.sqrt_sq (by positivity)
  have w427748 : Real.binEntropy p ≤ 2 * √p + p := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_def]
    have h1 := w883580.w205811 hp0
    have h2 := w883580.w409189 hp1
    rw [Real.log_inv] at h1 h2
    linarith
  have w674706 : v ^ 20 * T = v ^ 18 := by
    have hT' : T = (v ^ 2)⁻¹ := by rw [w291978, inv_inv]
    rw [hT', show v ^ 20 = v ^ 18 * v ^ 2 by ring, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have hpT : p * (4 * T) ≤ 16 * (A ^ 8 * v ^ 18) := by
    calc p * (4 * T) ≤ 4 * (A ^ 8 * v ^ 20) * (4 * T) := mul_le_mul_of_nonneg_right hp (by linarith)
      _ = 16 * (A ^ 8 * (v ^ 20 * T)) := by ring
      _ = 16 * (A ^ 8 * v ^ 18) := by rw [w674706]
  have w472331 : w176568 p (4 * T) ≤ 3 * (A ^ 2 * v ^ 5) := by
    unfold w176568
    have hs : Real.binEntropy p + p * (4 * T) ≤ (3 * (A ^ 2 * v ^ 5)) ^ 2 := by
      rw [show (3 * (A ^ 2 * v ^ 5)) ^ 2 = 9 * (A ^ 4 * v ^ 10) by ring]
      linarith
    calc √(Real.binEntropy p + p * (4 * T)) ≤ √((3 * (A ^ 2 * v ^ 5)) ^ 2) := Real.sqrt_le_sqrt hs
      _ = 3 * (A ^ 2 * v ^ 5) := Real.sqrt_sq (by positivity)
  have w029106 : 0 ≤ w176568 p (4 * T) := Real.sqrt_nonneg _
  set E := 50 * e' + (20 * e' + 20 * w176568 p (4 * T)) with hE
  have w081660 : A ^ 2 * v ^ 6 ≤ A ^ 2 * v ^ 5 / 10 := by
    calc A ^ 2 * v ^ 6 = (A ^ 2 * v ^ 5) * v := by ring
      _ ≤ (A ^ 2 * v ^ 5) * (1 / 10) := mul_le_mul_of_nonneg_left w573381 (by positivity)
      _ = _ := by ring
  have w525367 : E ≤ 67 * (A ^ 2 * v ^ 5) := by rw [hE]; linarith
  have w944985 : √H ≤ v⁻¹ := by
    have h1 : H ≤ (v⁻¹) ^ 2 := by rw [inv_pow, w291978, inv_inv]; linarith
    calc √H ≤ √((v⁻¹) ^ 2) := Real.sqrt_le_sqrt h1
      _ = v⁻¹ := Real.sqrt_sq (by positivity)
  have w271495 : E * √H ≤ 67 * (A ^ 2 * v ^ 4) := by
    calc E * √H ≤ 67 * (A ^ 2 * v ^ 5) * v⁻¹ := mul_le_mul w525367 w944985 (Real.sqrt_nonneg _) (by positivity)
      _ = 67 * (A ^ 2 * (v ^ 5 * v⁻¹)) := by ring
      _ = 67 * (A ^ 2 * v ^ 4) := by
          rw [show v ^ 5 = v ^ 4 * v by ring, mul_assoc, mul_inv_cancel₀ w961853.ne', mul_one]
  have hX : 2 * o + 2 * E * √H ≤ (12 * (A * v ^ 2)) ^ 2 := by
    rw [show (12 * (A * v ^ 2)) ^ 2 = 144 * (A ^ 2 * v ^ 4) by ring]
    have : 0 ≤ A ^ 2 * v ^ 4 := by positivity
    linarith
  have w324854 : √(2 * o + 2 * E * √H) ≤ 12 * (A * v ^ 2) :=
    (Real.sqrt_le_sqrt hX).trans_eq (Real.sqrt_sq (by positivity))
  have w236722 : (T ^ c₁)⁻¹ = A := by rw [hTi, hA]
  rw [w236722]
  have hA2 : A ^ 2 ≤ A := pow_le_of_le_one w671926.le hA1 (by norm_num)
  have w496698 : v ^ 5 ≤ 1 / 10 ^ 5 := by
    have := pow_le_pow_left₀ w961853.le w573381 5; norm_num at this ⊢; linarith
  have w036524 : v ^ 2 ≤ 1 / 100 := by
    have := pow_le_pow_left₀ w961853.le w573381 2; norm_num at this ⊢; linarith
  have hb1 : A ^ 2 * v ^ 5 ≤ A * (1 / 10 ^ 5) := mul_le_mul hA2 w496698 (by positivity) w671926.le
  have hb2 : A * v ^ 2 ≤ A * (1 / 100) := mul_le_mul_of_nonneg_left w036524 w671926.le
  norm_num at hb1 hb2
  linarith

end w920300.w614766.w355752
