module
public import P.M91130
public import P.M95805
public import P.M00916
public import P.M23067
public import P.M36145

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base.w265753

open w920300.Base w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.Filter w920300.v193216

namespace w524673

theorem w655595 {Θ κ m w900349 w779472 : ℝ} (hΘ : 100 ≤ Θ) (w169478 : 1 ≤ κ) (w263410 : κ ≤ Θ) (hm1 : 1 ≤ m)
    (w394628 : m ≤ Θ) (w048902 : 0 ≤ w900349) (w160814 : w900349 ≤ Θ) (w656579 : 0 ≤ w779472) (w052934 : w779472 + 2 ≤ Θ) :
    ∃ σ : ℝ, 1 ≤ σ ∧ σ ≤ Θ ^ 3 ∧
      κ * (m + 1) * (w900349 + (w779472 + 2) * m + (w779472 + 2) * Real.log (κ * m)) ≤ σ ^ 2 := by
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w572771 : (1 : ℝ) ≤ κ * m := one_le_mul_of_one_le_of_one_le w169478 hm1
  have w597912 : 0 ≤ Real.log (κ * m) := Real.log_nonneg w572771
  have w232873 : Real.log (κ * m) ≤ Θ ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < κ * m)
    have h2 : κ * m ≤ Θ * Θ := mul_le_mul w263410 w394628 (by linarith) (by linarith)
    nlinarith
  have w096747 : 0 ≤ w900349 + (w779472 + 2) * m + (w779472 + 2) * Real.log (κ * m) := by positivity
  have w660186 : w900349 + (w779472 + 2) * m + (w779472 + 2) * Real.log (κ * m) ≤ 3 * Θ ^ 3 := by
    have h1 : (w779472 + 2) * m ≤ Θ * Θ := mul_le_mul w052934 w394628 (by linarith) (by linarith)
    have h2 : (w779472 + 2) * Real.log (κ * m) ≤ Θ * Θ ^ 2 := mul_le_mul w052934 w232873 w597912 (by linarith)
    have h3 : Θ ≤ Θ ^ 3 := le_self_pow₀ w650868 (by norm_num)
    have h4 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ w650868 (by norm_num)
    have e1 : Θ * Θ = Θ ^ 2 := by ring
    have e2 : Θ * Θ ^ 2 = Θ ^ 3 := by ring
    linarith
  have hQ : κ * (m + 1) * (w900349 + (w779472 + 2) * m + (w779472 + 2) * Real.log (κ * m)) + 1 ≤ (Θ ^ 3) ^ 2 := by
    have h1 : κ * (m + 1) ≤ Θ * (2 * Θ) := mul_le_mul w263410 (by linarith) (by linarith) (by linarith)
    have h2 : κ * (m + 1) * (w900349 + (w779472 + 2) * m + (w779472 + 2) * Real.log (κ * m)) ≤
        Θ * (2 * Θ) * (3 * Θ ^ 3) := mul_le_mul h1 w660186 w096747 (by positivity)
    have h5 : (1 : ℝ) ≤ Θ ^ 5 := one_le_pow₀ w650868
    have w911673 := mul_le_mul_of_nonneg_right hΘ (by positivity : (0 : ℝ) ≤ Θ ^ 5)
    have e1 : Θ * (2 * Θ) * (3 * Θ ^ 3) = 6 * Θ ^ 5 := by ring
    have e2 : Θ * Θ ^ 5 = (Θ ^ 3) ^ 2 := by ring
    linarith
  have w307765 : 0 ≤ κ * (m + 1) * (w900349 + (w779472 + 2) * m + (w779472 + 2) * Real.log (κ * m)) := by positivity
  refine ⟨Real.sqrt (κ * (m + 1) * (w900349 + (w779472 + 2) * m + (w779472 + 2) * Real.log (κ * m)) + 1), ?_, ?_, ?_⟩
  · simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤
      κ * (m + 1) * (w900349 + (w779472 + 2) * m + (w779472 + 2) * Real.log (κ * m)) + 1)
  · calc _ ≤ Real.sqrt ((Θ ^ 3) ^ 2) := Real.sqrt_le_sqrt hQ
      _ = Θ ^ 3 := Real.sqrt_sq (by positivity)
  · rw [Real.sq_sqrt (by linarith)]; linarith

theorem w064138 {m Λ e E : ℝ} (hm1 : 1 ≤ m) (w437587 : 0 ≤ Λ) (he : 0 ≤ e) (hE : 0 ≤ E) :
    (5 * m)⁻¹ * (Λ + 2 * (5 * m)) ≤ Λ + 2 ∧ (5 * m)⁻¹ * e ≤ e + E := by
  have hc1 : (5 * m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have w672386 : (5 * m)⁻¹ * (5 * m) = 1 := inv_mul_cancel₀ (by positivity)
  have h1 := mul_le_mul_of_nonneg_right hc1 w437587
  have h2 := mul_le_mul_of_nonneg_right hc1 he
  have e1 : (5 * m)⁻¹ * (Λ + 2 * (5 * m)) = (5 * m)⁻¹ * Λ + 2 * ((5 * m)⁻¹ * (5 * m)) := by ring
  refine ⟨?_, ?_⟩
  · rw [e1, w672386]; linarith
  · linarith

set_option maxHeartbeats 800000 in
theorem w661932 {T h Θ m σ R' D o : ℝ} (ω : v052466) (hT : 100 ≤ T) (hΘ : 100 ≤ Θ)
    (w731313 : Θ ^ 1300 ≤ T) (w809997 : T ^ 1300 ≤ h) (w311977 : Real.log (h * T) ≤ Θ)
    (hw : (h * T) ^ 1300 ≤ ω.Λ) (hm1 : 1 ≤ m) (w394628 : m ≤ Θ) (hσ1 : 1 ≤ σ) (w717674 : σ ≤ Θ ^ 3)
    (hR1 : 1 ≤ R') (hRT : R' ≤ T ^ (1 / 2 : ℝ)) (hD0 : 0 ≤ D) (w706330 : D ≤ h * T) (ho : 0 ≤ o) :
    w142918 ((h * T) ^ 9) (T ^ 2) T⁻¹ ∧ (5 * m)⁻¹ ≤ T ^ 2 ∧ 5 * m ≤ T ^ 2 ∧ R' ≤ T ^ 2 ∧ σ ≤ T ^ 2 ∧
    D ≤ (h * T) ^ 9 / 10 ^ 9 ∧
    R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 ≤ T ^ 2 ∧
    D + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) ≤ (h * T) ^ 9 / 10 ^ 9 ∧
    R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 + T⁻¹ ≤ T ^ 2 ∧
    D + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) ≤
      (h * T) ^ 9 / 10 ^ 9 ∧
    (5 * m)⁻¹ * (R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 + T⁻¹) + T⁻¹ ≤ R' + Θ ^ 5 ∧
    (5 * m)⁻¹ * (D + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9)) +
      (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) ≤ (5 * m)⁻¹ * D + T ^ 1300 ∧
    (5 * m)⁻¹ * (o + (2 * (5 * m) + 1) * T⁻¹ + 2 * T⁻¹) + T⁻¹ ≤ o + T ^ (-(49 / 50 : ℝ)) := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w404670 : (0 : ℝ) < T := by linarith
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w116539 : ∀ k : ℕ, k ≤ 1300 → Θ ^ k ≤ T := fun k hk => (pow_le_pow_right₀ w650868 hk).trans w731313
  have w193333 : T ≤ T ^ 1300 := le_self_pow₀ w857782 (by norm_num)
  have w112154 : T ≤ h := w193333.trans w809997
  have w420040 : (1 : ℝ) ≤ h := by linarith
  have w767044 : (0 : ℝ) < h := by linarith
  have w306346 : (1 : ℝ) ≤ h * T := one_le_mul_of_one_le_of_one_le w420040 w857782
  have w347194 : T ≤ h * T := le_mul_of_one_le_left w404670.le w420040
  have w180663 : Real.log T ≤ Θ := (Real.log_le_log w404670 w347194).trans w311977
  have w671688 : Θ ≤ T := by simpa using w116539 1 (by norm_num)
  have w134156 : Θ ^ 3 ≤ T := w116539 3 (by norm_num)
  have w883107 : Θ ^ 6 ≤ T := w116539 6 (by norm_num)
  have w957931 : (10 : ℝ) ^ 10 ≤ T := by
    have : (100 : ℝ) ^ 5 ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) hΘ 5
    have h5 : Θ ^ 5 ≤ T := w116539 5 (by norm_num)
    norm_num at this ⊢; linarith
  have w414016 : 100 * T ≤ T ^ 2 := by
    calc 100 * T ≤ T * T := mul_le_mul_of_nonneg_right hT w404670.le
      _ = T ^ 2 := by ring
  have w179835 : 0 < T⁻¹ := inv_pos.mpr w404670
  have w833117 : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ w857782
  have w940100 : σ ≤ T := w717674.trans w134156
  have w161161 : R' ≤ T := by
    have := Real.rpow_le_rpow_of_exponent_le w857782 (show (1 / 2 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at this; linarith
  have w080981 : w142918 ((h * T) ^ 9) (T ^ 2) T⁻¹ := by
    have w004267 : h * T ≤ (h * T) ^ 9 := le_self_pow₀ w306346 (by norm_num)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linarith
    · have := pow_le_pow_left₀ (by norm_num) w957931 2
      norm_num at this ⊢; linarith
    · have h1 : T ^ 2 ≤ (h * T) ^ 2 := pow_le_pow_left₀ w404670.le w347194 2
      have h2 : (h * T) ^ 2 ≤ (h * T) ^ 9 := pow_le_pow_right₀ w306346 (by norm_num)
      linarith
    · have h1 : (T ^ 2) ^ 8 ≤ (T * T) ^ 9 := by
        have e1 : (T ^ 2) ^ 8 = T ^ 16 := by ring
        have e2 : (T * T) ^ 9 = T ^ 18 := by ring
        rw [e1, e2]; exact pow_le_pow_right₀ w857782 (by norm_num)
      have h2 : (T * T) ^ 9 ≤ (h * T) ^ 9 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right w112154 w404670.le) 9
      linarith
    · rw [one_div]; exact inv_anti₀ w404670 (by linarith only [w414016, hT])
    · exact w833117
    · refine ⟨ω, ?_⟩
      rw [← pow_mul]
      exact (pow_le_pow_right₀ w306346 (by norm_num)).trans hw
  have w423033 : 0 ≤ Real.log (σ / T⁻¹) := by
    rw [div_inv_eq_mul]; exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hσ1 w857782)
  have w654098 : Real.log (σ / T⁻¹) ≤ 2 * Θ := by
    rw [div_inv_eq_mul]
    have h1 : Real.log (σ * T) ≤ Real.log (T * T) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right w940100 w404670.le)
    have h2 : Real.log (T * T) = 2 * Real.log T := by
      rw [Real.log_mul (by positivity) (by positivity)]; ring
    linarith only [h1, h2, w180663]
  have hP0 : 0 ≤ σ * (1 + Real.log (σ / T⁻¹)) := by positivity
  have hP : σ * (1 + Real.log (σ / T⁻¹)) ≤ Θ ^ 3 * (3 * Θ) :=
    mul_le_mul w717674 (by linarith) (by linarith) (by positivity)
  have w780938 : 5 * m * (σ * (1 + Real.log (σ / T⁻¹))) ≤ 5 * Θ * (Θ ^ 3 * (3 * Θ)) :=
    mul_le_mul (by linarith) hP hP0 (by positivity)
  have w989278 : 100 * Θ ^ 5 ≤ Θ ^ 6 := by
    have := mul_le_mul_of_nonneg_right hΘ (by positivity : (0 : ℝ) ≤ Θ ^ 5)
    have e : Θ * Θ ^ 5 = Θ ^ 6 := by ring
    linarith
  have w723012 : 100 * Θ ^ 4 ≤ Θ ^ 5 := by
    have := mul_le_mul_of_nonneg_right hΘ (by positivity : (0 : ℝ) ≤ Θ ^ 4)
    have e : Θ * Θ ^ 4 = Θ ^ 5 := by ring
    linarith
  have w188036 : 5 * Θ * (Θ ^ 3 * (3 * Θ)) = 15 * Θ ^ 5 := by ring
  have w482264 : Θ ^ 3 * (3 * Θ) = 3 * Θ ^ 4 := by ring
  have w316332 : R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 =
      R' + 20 * (5 * m * (σ * (1 + Real.log (σ / T⁻¹)))) + 1 := by ring
  have w367731 : R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 ≤ 5 * T := by
    rw [w316332]; linarith only [w161161, w780938, w188036, w989278, w883107, w857782]
  have w604852 : Real.log ((h * T) ^ 9) = 9 * Real.log (h * T) := by
    rw [Real.log_pow]; push_cast; ring
  have w461334 : 0 ≤ Real.log (h * T) := Real.log_nonneg w306346
  have w327424 : 0 ≤ (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) := by rw [w604852]; positivity
  have w214926 : (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) ≤ T ^ 13 := by
    rw [w604852]
    have e : (T ^ 2) ^ 6 = T ^ 12 := by ring
    rw [e]
    have w422154 : 9 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have w155282 : Θ ^ 2 ≤ T := w116539 2 (by norm_num)
    have w089285 : Θ * Θ = Θ ^ 2 := by ring
    have w004267 : 9 * Real.log (h * T) ≤ T := by linarith only [w422154, w155282, w089285, w311977]
    calc T ^ 12 * (9 * Real.log (h * T)) ≤ T ^ 12 * T := mul_le_mul_of_nonneg_left w004267 (by positivity)
      _ = T ^ 13 := by ring
  have w913415 : h * T ^ 17 ≤ (h * T) ^ 9 := by
    have w376869 : T ^ 8 ≤ h ^ 8 := pow_le_pow_left₀ w404670.le w112154 8
    have e1 : (h * T) ^ 9 = h * h ^ 8 * T ^ 9 := by ring
    have e2 : h * T ^ 17 = h * T ^ 8 * T ^ 9 := by ring
    rw [e1, e2]; gcongr
  have w428641 : 10 * (h * T ^ 16) ≤ (h * T) ^ 9 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]
    have e : h * T ^ 17 = (h * T ^ 16) * T := by ring
    have h0 : 0 ≤ h * T ^ 16 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left w957931 h0, w913415, e]
  have w337249 : ∀ k : ℕ, k ≤ 16 → T ^ k ≤ h * T ^ 16 := fun k hk =>
    (pow_le_pow_right₀ w857782 hk).trans (le_mul_of_one_le_left (by positivity) w420040)
  have w410369 : h * T ≤ h * T ^ 16 := by
    have h2 : T ≤ T ^ 16 := le_self_pow₀ w857782 (by norm_num)
    exact mul_le_mul_of_nonneg_left h2 w767044.le
  have w645489 : T ^ 13 ≤ h * T ^ 16 := w337249 13 (by norm_num)
  have w587804 : 3 * T ^ 13 ≤ T ^ 1300 := by
    have h1 : 3 * T ^ 13 ≤ T ^ 14 := by
      have h3 := mul_le_mul_of_nonneg_left (by linarith : (3 : ℝ) ≤ T) (pow_pos w404670 13).le
      have e : T ^ 14 = T ^ 13 * T := by ring
      linarith only [h3, e]
    exact h1.trans (pow_le_pow_right₀ w857782 (by norm_num))
  have w025725 : (6 : ℝ) ^ 50 ≤ T :=
    (pow_le_pow_left₀ (by norm_num) (by linarith : (6 : ℝ) ≤ Θ) 50).trans (w116539 50 (by norm_num))
  have w911673 : (6 : ℝ) ≤ T ^ (1 / 50 : ℝ) := by
    have w727708 : ((6 : ℝ) ^ 50) ^ (1 / 50 : ℝ) = 6 := by
      rw [show (1 / 50 : ℝ) = ((50 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    rw [← w727708]
    exact Real.rpow_le_rpow (by positivity) w025725 (by norm_num)
  have w706548 : T ^ (-(49 / 50 : ℝ)) = T ^ (1 / 50 : ℝ) * T⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add w404670]; norm_num
  have w465448 : 6 * T⁻¹ ≤ T ^ (-(49 / 50 : ℝ)) := by
    rw [w706548]; exact mul_le_mul_of_nonneg_right w911673 w179835.le
  have hc0 : (0 : ℝ) ≤ (5 * m)⁻¹ := by positivity
  have hc1 : (5 * m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have w672386 : (5 * m)⁻¹ * (5 * m) = 1 := inv_mul_cancel₀ (by positivity)
  have w662035 : 0 ≤ h * T ^ 16 := by positivity
  have w472762 : (1 : ℝ) ≤ Θ ^ 4 := one_le_pow₀ w650868
  refine ⟨w080981, hc1.trans (one_le_pow₀ w857782), by linarith only [w394628, w671688, w414016, hT],
    by linarith only [w161161, w414016, hT], by linarith only [w940100, w414016, hT],
    by linarith only [w706330, w410369, w428641, w662035], by linarith only [w367731, w414016, hT],
    by linarith only [w706330, w410369, w214926, w645489, w428641, w662035], by linarith only [w367731, w833117, w414016, hT],
    by linarith only [w706330, w410369, w214926, w645489, w428641, w662035], ?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right hc1 (by linarith : (0 : ℝ) ≤ R')
    have h2 := mul_le_mul_of_nonneg_right hc1 (by positivity : (0 : ℝ) ≤ 1 + T⁻¹)
    have h4 : (5 * m)⁻¹ * (R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 + T⁻¹) =
        (5 * m)⁻¹ * R' + 20 * ((5 * m)⁻¹ * (5 * m) * (σ * (1 + Real.log (σ / T⁻¹)))) +
          (5 * m)⁻¹ * (1 + T⁻¹) := by ring
    rw [h4, w672386, one_mul]
    linarith only [h1, h2, hP, w482264, w833117, w723012, w472762]
  · have h1 := mul_le_mul_of_nonneg_right hc1 (add_nonneg w327424 w327424)
    have h4 : (5 * m)⁻¹ * (D + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9)) =
        (5 * m)⁻¹ * D + (5 * m)⁻¹ * ((T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) +
          (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9)) := by ring
    rw [h4]
    linarith only [h1, w214926, w587804]
  · have h1 := mul_le_mul_of_nonneg_right hc1 ho
    have h2 := mul_le_mul_of_nonneg_right hc1 w179835.le
    have h4 : (5 * m)⁻¹ * (o + (2 * (5 * m) + 1) * T⁻¹ + 2 * T⁻¹) =
        (5 * m)⁻¹ * o + 2 * ((5 * m)⁻¹ * (5 * m)) * T⁻¹ + 3 * ((5 * m)⁻¹ * T⁻¹) := by ring
    rw [h4, w672386]
    linarith only [h1, h2, w465448]

end w524673

theorem w133562 (hH : w883580.w416668) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∀ w779472 cs : ℕ, ∃ C c : ℕ, ∀ (B x : ℝ) (w : w883580.w178017) (sc : w816080)
    (h η ε Θ : ℝ) (m κ kl w202795 N R : ℕ) [NeZero N], ∀ hS : w437033 ce C c B x sc h η ε Θ m κ kl w202795 N R,
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), w604850 w779472 𝓔 N →
    ∀ (U δ e₁ S Λ e R' D o : ℝ),
      (N : ℝ) * (w779472 : ℝ) ^ m * ((κ : ℝ) * m) ^ w779472 * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      S ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log 𝓔.card + Fintype.card (w536022 κ m) * Real.log N ≤ S →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) →
      0 ≤ δ → 0 ≤ e₁ → 0 ≤ e → 0 ≤ o →
      (∀ (Q : ℕ) [NeZero Q], (∃ k : ℕ, Q = 2 ^ k) → (N : ℝ) * (w779472 : ℝ) ^ m * ((κ : ℝ) * m) ^ w779472 * (h * sc.T) ^ c ≤ Q → (3 * sc.n * Real.log sc.Y) ≤ Real.log Q → Real.log Q ≤ U →
        ∀ J : ∀ α : w536022 κ m, w.w514595 sc Q ((w891380 η m α.2).w321324 h η),
          Le (w870006 𝓔 N Q) (w889322.smul (m : ℝ≥0) (w889322.v361912 fun α => (J α).tow223076.tow889322)) (w204465 (w := w) 𝓔 N (w964453 h) R)
            (δ * Real.sqrt (Fintype.card (w536022 κ m)))) →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (w779472 : ℝ) ^ m * ((κ : ℝ) * m) ^ w779472 * sc.T ^ cs ≤ N →
          ((w779472 : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : w536022 κ m, w551197 w sc N₁ (w715442 hS.w623496 kl kl w202795 α), (∀ α, w648824.w464626 (ζ α)) →
          Le (w137588 (𝓔 := 𝓔) (N₁ := N₁)) (w204465 (w := w) 𝓔 N (w964453 h) R) (w889322.smul (5 * m : ℝ≥0) (w889322.v361912 fun α => (ζ α).tow889322)) e₁) →
      v974137 (w204465 (w := w) 𝓔 N (w964453 h) R) S Λ e → v542217 (w204465 (w := w) 𝓔 N (w964453 h) R) R' D o →
      v974137 (w257361 (w := w) 𝓔 N (w964453 h) R) S (Λ + 2) (e + w648824.v670591 sc 9) ∧
        v542217 (w257361 (w := w) 𝓔 N (w964453 h) R) (R' + Θ ^ C) ((5 * m : ℝ)⁻¹ * D + sc.T ^ c) (o + sc.T ^ (-(49 / 50 : ℝ))) := by
  refine ⟨0, fun ce _ w779472 cs => ⟨w779472 + 20, 1300, ?_⟩⟩
  intro B x w sc h η ε Θ m κ kl w202795 N R _ hS 𝓔 w608516 U δ e₁ S Λ e R' D o _ _ _ _ hSc w437587 _ hD0 w706330 hR1 hRT _ _ he ho _ _
    hMod w890316
  have hC : ((w779472 + 20 : ℕ) : ℝ) = (w779472 : ℝ) + 20 := by push_cast; ring
  have w641282 := hS.w589959
  rw [hC] at w641282
  have w650868 : (1 : ℝ) ≤ Θ := by linarith [hS.w076532]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hS.m_pos
  have w741283 : 1 ≤ κ := by
    have hε := hS.ε_pos
    have w513758 : 1 ≤ ε⁻¹ := by rw [← one_div, le_div_iff₀ hε]; linarith [hS.w421817]
    have h1 : (1 : ℝ) ≤ ε⁻¹ ^ 2 := one_le_pow₀ w513758
    have h2 : (1 : ℝ) ≤ κ := by rw [hS.w219194]; exact h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have w169478 : (1 : ℝ) ≤ κ := by exact_mod_cast w741283
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have w048902 : 0 ≤ Real.log N := Real.log_nonneg hN1
  obtain ⟨σ, hσ1, w717674, w901466⟩ := w524673.w655595 hS.w076532 w169478 hS.w592938 hm1 hS.w937904 w048902 hS.w880545
    (Nat.cast_nonneg w779472) (by linarith)
  have hcard : Real.log (Fintype.card (w799124 𝓔 N)) ≤ σ ^ 2 :=
    (w530041.w571668 w779472 𝓔 N hS.m_pos w741283 w608516).trans w901466
  obtain ⟨w080981, hc1, w653026, w043364, w127306, w110546, w367731, w469865, w347094, w999239, w181890, w065424, w083828⟩ :=
    w524673.w661932 sc.ω sc.w487912 hS.w076532 hS.w817031 hS.w370779.w712866 hS.w198321 hS.w370779.w659948 hm1 hS.w937904 hσ1 w717674
      hR1 hRT hD0 w706330 ho
  have w310531 : Θ ^ 5 ≤ Θ ^ (w779472 + 20) := pow_le_pow_right₀ w650868 (by omega)
  have w889731 : Real.log (Fintype.card ↥𝓔) ≤ S := by
    rw [Fintype.card_coe]
    have : 0 ≤ (Fintype.card (w536022 κ m) : ℝ) * Real.log N := mul_nonneg (Nat.cast_nonneg _) w048902
    linarith
  haveI : Nonempty ↥𝓔 := w608516.1.to_subtype
  have w032394 : 0 ≤ w648824.v670591 sc 9 := by unfold w648824.v670591; exact Real.rpow_nonneg (by linarith [sc.w487912]) _
  have w245098 := w524673.w064138 hm1 w437587 he w032394
  refine ⟨?_, ?_⟩
  ·
    unfold w257361
    refine w132258 (w171939 ((5 * m : ℝ≥0)⁻¹) (w911124 (w892367 (v477383.w546029 _)
      (w498021 (5 * m : ℝ≥0) Prod.fst w889731 hMod)))) ?_ ?_
    · simpa only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using w245098.1
    · simpa only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using w245098.2
  ·
    unfold w257361
    refine w975957 (w949402 w080981 ((5 * m : ℝ≥0)⁻¹) ?c1 ?w080042 w999239
      (w091555 w080981 ?r2 w469865 (w272972 (v477383.w546029 _)
        (w927296 w080981 (5 * m : ℝ≥0) ?w288486 Prod.fst hσ1 w127306 ?hH w043364 w110546 w890316)))) ?R ?D ?O
    case hH =>
      intro X hX
      open w357961.w080701.w063112 in
      exact (w899499 hX.1 fun ω ω' h => by simp only [h]).trans ((w369767.H hX).le.trans hcard)
    case c1 => simpa only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using hc1
    case w288486 => simpa only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using w653026
    case r2 => simpa only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using w367731
    case w080042 => simpa only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using w347094
    case R =>
      simp only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat]
      exact w181890.trans (add_le_add (le_refl R') w310531)
    case D => simpa only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using w065424
    case O => simpa only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using w083828

end w920300.Base.w265753
