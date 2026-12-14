module
public import P.M95884
public import P.M95025

@[expose] public section

noncomputable section

namespace w920300.v468098.w784141.w561125

open w883580 w920300.v468098

theorem w660518 {w654877 D C h W ρ E T Θ : ℝ} {K : ℕ} (w930347 : 0 ≤ w654877) (w448513 : w654877 ≤ Θ) (hD0 : 0 ≤ D) (hD : D ≤ h * Θ)
    (w819175 : 0 ≤ C) (hC : C ≤ Θ ^ K) (w547309 : 0 ≤ W) (hW : W ≤ Θ ^ 2) (w401770 : 0 ≤ ρ) (hρ : ρ ≤ 2 * Θ)
    (w076856 : 0 ≤ E) (hE : E ≤ Θ) (hΘ : 100 ≤ Θ) (hTK : Θ ^ (K + 20) ≤ T) (hh : T ^ 8 ≤ h)
    (w463900 : Real.log (h * T ^ 2) ≤ 2 * Θ) :
    w654877 * D + C * h * W * ρ * (E + 1) + T ^ 6 * Real.log (h * T ^ 2) ≤ h * T ^ 2 / 10 ^ 9 := by
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have hP1 : (1 : ℝ) ≤ Θ ^ K := one_le_pow₀ w650868
  have w857782 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ w650868) hTK
  have w767044 : (0 : ℝ) ≤ h := le_trans (by positivity) hh
  set H := h * Θ ^ 4 * Θ ^ K with hH
  have a1 : w654877 * D ≤ H := by
    calc w654877 * D ≤ Θ * (h * Θ) := mul_le_mul w448513 hD hD0 (by linarith)
      _ = h * Θ ^ 2 * 1 := by ring
      _ ≤ h * Θ ^ 4 * Θ ^ K := by
        apply mul_le_mul _ hP1 (by norm_num) (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w650868 (by norm_num)) w767044
  have a2 : C * h * W * ρ * (E + 1) ≤ 4 * H := by
    have e1 : C * h * W ≤ Θ ^ K * h * Θ ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hC w767044) hW w547309 (by positivity)
    have e2 : C * h * W * ρ ≤ Θ ^ K * h * Θ ^ 2 * (2 * Θ) := mul_le_mul e1 hρ w401770 (by positivity)
    have w694113 : C * h * W * ρ * (E + 1) ≤ Θ ^ K * h * Θ ^ 2 * (2 * Θ) * (2 * Θ) :=
      mul_le_mul e2 (by linarith) (by linarith) (by positivity)
    calc _ ≤ Θ ^ K * h * Θ ^ 2 * (2 * Θ) * (2 * Θ) := w694113
      _ = 4 * H := by rw [hH]; ring
  have w787238 : Θ ^ K * Θ ^ 20 ≤ T := by rw [← pow_add]; exact hTK
  have w306891 : (10 : ℝ) ^ 32 ≤ Θ ^ 16 := by
    calc (10 : ℝ) ^ 32 = 100 ^ 16 := by norm_num
      _ ≤ Θ ^ 16 := pow_le_pow_left₀ (by norm_num) hΘ 16
  have hHT : 10 ^ 32 * H ≤ h * T ^ 2 := by
    have w747348 : H * Θ ^ 16 ≤ h * T := by
      calc H * Θ ^ 16 = h * (Θ ^ K * Θ ^ 20) := by rw [hH]; ring
        _ ≤ h * T := mul_le_mul_of_nonneg_left w787238 w767044
    have w583709 : h * T ≤ h * T ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) w767044
    have w152520 : 0 ≤ H := by positivity
    nlinarith
  have w240912 : T ^ 6 * Real.log (h * T ^ 2) ≤ T ^ 6 * (2 * Θ) := mul_le_mul_of_nonneg_left w463900 (by positivity)
  have w671688 : 2 * Θ * 10 ^ 10 ≤ T ^ 4 := by
    have c1 : Θ ^ 20 ≤ T := le_trans (le_mul_of_one_le_left (by positivity) hP1) w787238
    have c2 : 2 * Θ * 10 ^ 10 ≤ Θ ^ 20 := by
      have : (10 : ℝ) ^ 10 * 2 ≤ Θ ^ 19 := by
        calc (10 : ℝ) ^ 10 * 2 ≤ 100 ^ 19 := by norm_num
          _ ≤ Θ ^ 19 := pow_le_pow_left₀ (by norm_num) hΘ 19
      have e : Θ ^ 20 = Θ * Θ ^ 19 := by ring
      rw [e]; nlinarith
    have w915672 : T ≤ T ^ 4 := le_self_pow₀ w857782 (by norm_num)
    linarith
  have w957931 : T ^ 6 * (2 * Θ) * 10 ^ 10 ≤ h * T ^ 2 := by
    calc T ^ 6 * (2 * Θ) * 10 ^ 10 = T ^ 6 * (2 * Θ * 10 ^ 10) := by ring
      _ ≤ T ^ 6 * T ^ 4 := mul_le_mul_of_nonneg_left w671688 (by positivity)
      _ = T ^ 8 * T ^ 2 := by ring
      _ ≤ h * T ^ 2 := mul_le_mul_of_nonneg_right hh (by positivity)
  have w152520 : 0 ≤ H := by positivity
  have hx : 0 ≤ h * T ^ 2 := by positivity
  nlinarith

theorem w319737 {w654877 w588463 D C h W ρ E T Θ : ℝ} (w448513 : w654877 ≤ w588463) (hD0 : 0 ≤ D) (hC : 0 ≤ C) (hW : 1 ≤ W)
    (hρ : 1 ≤ ρ) (w076856 : 0 ≤ E) (hΘ : 100 ≤ Θ) (w017821 : Θ ^ 2 ≤ T) (hh : T ^ 8 ≤ h)
    (w463900 : Real.log (h * T ^ 2) ≤ 2 * Θ) :
    w654877 * D + C * h * W * ρ * (E + 1) + 3 * T ^ 6 * Real.log (h * T ^ 2) ≤
      w588463 * D + (C + 1) * h * W * ρ * (E + 1) := by
  have w857782 : (1 : ℝ) ≤ T := le_trans (by nlinarith) w017821
  have w767044 : 0 ≤ h := le_trans (by positivity) hh
  have a1 : w654877 * D ≤ w588463 * D := mul_le_mul_of_nonneg_right w448513 hD0
  have a2 : h ≤ h * W * ρ * (E + 1) := by
    have : (1 : ℝ) ≤ W * ρ * (E + 1) := by
      have := mul_le_mul hW hρ (by norm_num) (by linarith)
      nlinarith
    nlinarith
  have a3 : 3 * T ^ 6 * Real.log (h * T ^ 2) ≤ h := by
    have w747348 : 3 * T ^ 6 * Real.log (h * T ^ 2) ≤ 3 * T ^ 6 * (2 * Θ) :=
      mul_le_mul_of_nonneg_left w463900 (by positivity)
    have w583709 : 6 * Θ ≤ T ^ 2 := by nlinarith
    have w462446 : 3 * T ^ 6 * (2 * Θ) ≤ T ^ 8 := by
      calc 3 * T ^ 6 * (2 * Θ) = T ^ 6 * (6 * Θ) := by ring
        _ ≤ T ^ 6 * T ^ 2 := mul_le_mul_of_nonneg_left w583709 (by positivity)
        _ = T ^ 8 := by ring
    linarith
  nlinarith

theorem w247907 {T : ℝ} (hT : 1 ≤ T) (ht : 10 ≤ T ^ (1 / 1000 : ℝ)) : 10 * T⁻¹ ≤ T ^ (-(9 / 10 : ℝ)) := by
  have w404670 : 0 < T := by linarith
  have h1 : T ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have e : T ^ (-(9 / 10 : ℝ)) = T ^ (1 / 10 : ℝ) * T⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add w404670]; norm_num
  rw [e]
  exact mul_le_mul_of_nonneg_right (ht.trans h1) (inv_nonneg.mpr w404670.le)

theorem w952522 {w223361 o θ T : ℝ} (hθ : θ ≤ 1) (hT : 1 ≤ T) (ht : 10 ≤ T ^ (1 / 1000 : ℝ)) :
    w223361 * o + T ^ (-(9 / 10 : ℝ)) + (2 * θ + 8) * T⁻¹ ≤ w223361 * o + 2 * T ^ (-(9 / 10 : ℝ)) := by
  have h1 := w247907 hT ht
  have h0 : 0 ≤ T⁻¹ := inv_nonneg.mpr (by linarith)
  nlinarith

theorem w465963 {U Θ w864910 : ℝ} (hl : w864910 ≤ Θ) (hΘ : 100 ≤ Θ) : U - Θ ^ 20 ≤ U - 3 * Θ ^ 2 - 20 * w864910 := by
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have h3 : Θ ^ 3 ≤ Θ ^ 20 := pow_le_pow_right₀ w650868 (by norm_num)
  have h2 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by
    have e : Θ ^ 3 = Θ * Θ ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right hΘ (by positivity)
  nlinarith


theorem w137634 {G M w219439 δ a c e b : ℝ} (hM : 1 ≤ M) (w736210 : 0 ≤ G) (hG : G ≤ M * w219439 ^ 2) (w285842 : 1 ≤ w219439)
    (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hc : 0 ≤ c) (he : 0 ≤ e) (hb : 0 ≤ b) (ht : a + c + e + b ≤ 10) :
    (Real.sqrt G + ((a + c) * Real.sqrt M + e + b)) ^ 2 - G + 20 * (δ + c) * M * w219439 ≤
      M * (w219439 * (12 * (a + c + e + b) + 20 * (δ + c))) := by
  have w646646 : 0 ≤ M := by linarith
  have w630804 : 1 ≤ Real.sqrt M := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hM
  have w232626 : Real.sqrt M ^ 2 = M := Real.sq_sqrt w646646
  have hsG : Real.sqrt G ≤ Real.sqrt M * w219439 := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ w219439), ← Real.sqrt_mul w646646]; exact Real.sqrt_le_sqrt hG
  have w834989 : Real.sqrt G ^ 2 = G := Real.sq_sqrt w736210
  have w615067 : 0 ≤ Real.sqrt G := Real.sqrt_nonneg G
  set s := a + c + e + b with hs
  have hs0 : 0 ≤ s := by positivity
  have hx0 : 0 ≤ (a + c) * Real.sqrt M + e + b := by positivity
  have hx : (a + c) * Real.sqrt M + e + b ≤ s * Real.sqrt M := by rw [hs]; nlinarith
  have e1 : (Real.sqrt G + ((a + c) * Real.sqrt M + e + b)) ^ 2 - G =
      2 * Real.sqrt G * ((a + c) * Real.sqrt M + e + b) + ((a + c) * Real.sqrt M + e + b) ^ 2 := by
    linear_combination w834989
  have e2 : 2 * Real.sqrt G * ((a + c) * Real.sqrt M + e + b) ≤ 2 * M * w219439 * s := by
    calc 2 * Real.sqrt G * ((a + c) * Real.sqrt M + e + b)
        ≤ 2 * (Real.sqrt M * w219439) * (s * Real.sqrt M) := by gcongr
      _ = 2 * Real.sqrt M ^ 2 * w219439 * s := by ring
      _ = 2 * M * w219439 * s := by rw [w232626]
  have w694113 : ((a + c) * Real.sqrt M + e + b) ^ 2 ≤ 10 * M * w219439 * s := by
    calc ((a + c) * Real.sqrt M + e + b) ^ 2 ≤ (s * Real.sqrt M) ^ 2 := by gcongr
      _ = s * s * Real.sqrt M ^ 2 := by ring
      _ ≤ s * 10 * M := by rw [w232626]; gcongr
      _ ≤ 10 * M * w219439 * s := by nlinarith [mul_nonneg (mul_nonneg w646646 hs0) (sub_nonneg.mpr w285842)]
  rw [e1]
  nlinarith

theorem w183099 {M T S s0 : ℝ} (hT : 1 ≤ T) (w646646 : 0 ≤ M) (hM : M ≤ T) (hS0 : 0 ≤ S) (hS : S ≤ T)
    (hs0 : 0 ≤ s0) (h1 : 4 * T ^ (-(3 / 4 : ℝ)) ≤ s0 ^ 2) : w001460 (M * (T ^ 4)⁻¹) S ≤ s0 := by
  have w404670 : 0 < T := by linarith
  have hTi : T⁻¹ ≤ T ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hx0 : 0 ≤ M * (T ^ 4)⁻¹ := by positivity
  have hx1 : M * (T ^ 4)⁻¹ ≤ T⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    calc M ≤ T := hM
      _ ≤ T⁻¹ * T ^ 4 := by
        rw [show T⁻¹ * T ^ 4 = T ^ 3 by field_simp]; exact le_self_pow₀ hT (by norm_num)
  have hx2 : M * (T ^ 4)⁻¹ * S ≤ T⁻¹ := by
    have : M * (T ^ 4)⁻¹ * S ≤ T * (T ^ 4)⁻¹ * T := by gcongr
    calc M * (T ^ 4)⁻¹ * S ≤ T * (T ^ 4)⁻¹ * T := this
      _ = (T ^ 2)⁻¹ := by field_simp
      _ ≤ T⁻¹ := inv_anti₀ w404670 (le_self_pow₀ hT (by norm_num))
  have hx3 : (M * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ T ^ (-(3 / 4 : ℝ)) := by
    calc (M * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ T⁻¹ ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow hx0 hx1 (by norm_num)
      _ = T ^ (-(3 / 4 : ℝ)) := by rw [Real.inv_rpow w404670.le, Real.rpow_neg w404670.le]
  unfold w001460
  rw [show s0 = Real.sqrt (s0 ^ 2) from (Real.sqrt_sq hs0).symm]
  apply Real.sqrt_le_sqrt
  linarith

theorem w608361 {sc : w816080} {η P : ℝ} (hT : 1 ≤ sc.T) (w458178 : 0 < η) (w387727 : η ≤ 1) (hP : 160000 ≤ P)
    (hP' : P * w648824.v670591 sc 9 ≤ η) :
    w648824.v670591 sc 4 ≤ Real.sqrt η / 200 ∧ w648824.w729643 sc ≤ Real.sqrt η / 200 ∧ sc.T⁻¹ ≤ Real.sqrt η / 200 ∧
      4 * sc.T ^ (-(3 / 4 : ℝ)) ≤ (Real.sqrt η / 200) ^ 2 := by
  have w404670 : 0 < sc.T := by linarith
  have he0 : 0 ≤ w648824.v670591 sc 9 := by unfold w648824.v670591; positivity
  have w683786 : w648824.v670591 sc 9 ≤ η / 160000 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have hsq : Real.sqrt η ^ 2 = η := Real.sq_sqrt w458178.le
  have w887682 : η ≤ Real.sqrt η := by
    have h1 : Real.sqrt η ≤ 1 := by rw [Real.sqrt_le_one]; exact w387727
    have h0 := Real.sqrt_nonneg η
    nlinarith
  have w341115 : sc.T ^ (-(3 / 4 : ℝ)) ≤ w648824.v670591 sc 9 := by
    unfold w648824.v670591; exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hTi : sc.T⁻¹ ≤ sc.T ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have h4 : w648824.v670591 sc 4 ≤ w648824.v670591 sc 9 := w406946.w345579 hT (by norm_num)
  have h3 : w648824.w729643 sc ≤ w648824.v670591 sc 9 := w406946.w345579 hT (by norm_num)
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  rw [div_pow, hsq]
  linarith

theorem w797205 {w219439 n δ δ₁ η x₁ x₂ x₃ x₄ : ℝ} (w186177 : 0 ≤ w219439) (w285842 : w219439 ≤ n) (hδ : 0 ≤ δ) (hδ₁ : 0 ≤ δ₁)
    (hη : 0 ≤ η) (h₁ : x₁ ≤ Real.sqrt η / 200) (h₂ : x₂ ≤ Real.sqrt η / 200) (h₃ : x₃ ≤ Real.sqrt η / 200)
    (h₄ : x₄ ≤ Real.sqrt η / 200) :
    w219439 * (12 * ((8 * δ₁ + Real.sqrt η + 4 * x₁) + x₂ + x₃ + 2 * x₄) + 20 * ((δ + Real.sqrt η + 3 * x₁) + x₂)) ≤
      400 * n * (δ + δ₁ + Real.sqrt η) := by
  have hs := Real.sqrt_nonneg η
  have w660186 : 12 * ((8 * δ₁ + Real.sqrt η + 4 * x₁) + x₂ + x₃ + 2 * x₄) + 20 * ((δ + Real.sqrt η + 3 * x₁) + x₂) ≤
      100 * (δ + δ₁ + Real.sqrt η) := by linarith
  have w096747 : 0 ≤ 100 * (δ + δ₁ + Real.sqrt η) := by positivity
  calc _ ≤ w219439 * (100 * (δ + δ₁ + Real.sqrt η)) := mul_le_mul_of_nonneg_left w660186 w186177
    _ ≤ n * (100 * (δ + δ₁ + Real.sqrt η)) := mul_le_mul_of_nonneg_right w285842 w096747
    _ ≤ 400 * n * (δ + δ₁ + Real.sqrt η) := by nlinarith

end w920300.v468098.w784141.w561125

end
