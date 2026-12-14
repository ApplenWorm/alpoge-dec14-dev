module

public import Mathlib

@[expose] public section

noncomputable section

namespace w920300.v599355.w134335.w803186

theorem w257529 {T h Θ N z D ε δ o U : ℝ} {n M c : ℕ} (hc : 20000 ≤ c) (hT : (100 : ℝ) ^ c ≤ T)
    (hΘ : 100 ≤ Θ) (w671688 : Θ ^ c ≤ T) (hh : T ^ c ≤ h) (hN1 : 1 ≤ N) (w690640 : N ≤ T ^ (1 / 2000 : ℝ))
    (hM : (M : ℝ) ≤ Θ) (w272055 : Real.log T ≤ Θ) (hz : z ≤ Θ) (hn : (n : ℝ) ≤ 2 * T ^ (1 / (c : ℝ)))
    (hD : 0 ≤ D) (w393929 : N * D ≤ h * T / 2) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 4) (ho : 0 ≤ o)
    (ho' : o ≤ T ^ (-(6 / 10 : ℝ))) (hδ : 0 ≤ δ) (hU : T ^ (1 / 1000 : ℝ) / 10 ≤ U) :
    (0 ≤ o + T ^ (-(19 / 20 : ℝ)) ∧ o + T ^ (-(19 / 20 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) ∧
        0 ≤ 2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) ∧ 2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) ≤ 1 ∧
        0 ≤ 2 * δ + T ^ (-((1 / 3 : ℝ) ^ 5)) ∧ N * D ≤ h * T) ∧
      (1 ≤ Θ ^ 5 * Real.sqrt N ∧ Θ ^ 5 * Real.sqrt N ≤ T ∧ 0 ≤ N * D + h ∧ N * D + h ≤ h * T ∧
        0 ≤ Real.sqrt N * (o + T ^ (-(19 / 20 : ℝ))) + 1 / T ∧
        Real.sqrt N * (o + T ^ (-(19 / 20 : ℝ))) + 1 / T ≤ ((2 * Θ) ^ 10)⁻¹ ∧
        0 ≤ 2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6)) ∧
        2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ 1) ∧
      2 * (Θ ^ 5 * Real.sqrt N) + (2 * Θ) ^ 11 * Real.sqrt ((M : ℝ) * N) * Real.log T ≤ T ∧ 1 ≤ h * T ∧
      (Real.sqrt N * (o + T ^ (-(19 / 20 : ℝ))) + 1 / T) + 2 / T + 2 * (1 / T) ≤
        Real.sqrt N * o + T ^ (-(9 / 10 : ℝ)) ∧
      z + 2 * n * Real.log 2 ≤ U - 20 * Real.log T ∧ 0 ≤ Real.log T := by
  have w857782 : 1 ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have w404670 : 0 < T := lt_of_lt_of_le one_pos w857782
  obtain ⟨u, w428303⟩ : ∃ u : ℝ, u = T ^ (1 / 20000 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := w428303 ▸ Real.rpow_pos_of_pos w404670 _
  have w533228 : ∀ (k : ℕ) (r : ℝ), r = k / 20000 → T ^ r = u ^ k := by
    intro k r hr
    rw [show r = (1 / 20000 : ℝ) * (k : ℝ) by rw [hr]; ring, Real.rpow_mul w404670.le, ← w428303,
      Real.rpow_natCast]
  have w408552 : ∀ (k : ℕ) (r : ℝ), r = k / 20000 → T ^ (-r) = (u ^ k)⁻¹ := by
    intro k r hr
    rw [Real.rpow_neg w404670.le, w533228 k r hr]
  have w000959 : T = u ^ 20000 := by
    have h := w533228 20000 1 (by norm_num)
    rwa [Real.rpow_one] at h
  have w850548 : 100 ≤ u := by
    have h1 : (100 : ℝ) ^ 20000 ≤ u ^ 20000 := by
      rw [← w000959]
      exact le_trans (pow_le_pow_right₀ (by norm_num) hc) hT
    exact (pow_le_pow_iff_left₀ (by norm_num) hu0.le (by norm_num)).mp h1
  have hu1 : 1 ≤ u := by linarith
  have w650868 : 1 ≤ Θ := by linarith
  have w573712 : Θ ≤ u := by
    have h1 : Θ ^ 20000 ≤ u ^ 20000 := by
      rw [← w000959]
      exact le_trans (pow_le_pow_right₀ w650868 hc) w671688
    exact (pow_le_pow_iff_left₀ (by linarith) hu0.le (by norm_num)).mp h1
  have w070485 : N ≤ u ^ 10 := by
    rw [w533228 10 (1 / 2000) (by norm_num)] at w690640
    exact w690640
  have w079495 : u ^ 20 / 10 ≤ U := by
    rw [w533228 20 (1 / 1000) (by norm_num)] at hU
    exact hU
  have hcu : T ^ (1 / (c : ℝ)) ≤ u := by
    rw [w428303]
    apply Real.rpow_le_rpow_of_exponent_le w857782
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hc)
  have hn2 : (n : ℝ) ≤ 2 * u := le_trans hn (by linarith)
  have w708310 : Real.sqrt N ≤ u ^ 5 := by
    calc Real.sqrt N ≤ Real.sqrt ((u ^ 5) ^ 2) :=
          Real.sqrt_le_sqrt (le_trans w070485 (le_of_eq (by ring)))
      _ = u ^ 5 := Real.sqrt_sq (pow_nonneg hu0.le 5)
  have w019475 : 1 ≤ Real.sqrt N := by simpa using Real.sqrt_le_sqrt hN1
  have w154330 : 0 ≤ Real.log T := Real.log_nonneg w857782
  have hp : ∀ k : ℕ, 0 ≤ (u ^ k)⁻¹ := fun k => inv_nonneg.mpr (pow_nonneg hu0.le k)
  have w424931 : ∀ a b : ℕ, a < b → (u ^ b)⁻¹ * 100 ≤ (u ^ a)⁻¹ := by
    intro a b hab
    obtain ⟨d, rfl⟩ : ∃ d, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
    have hd : 100 ≤ u ^ (d + 1) := le_trans w850548 (le_self_pow₀ hu1 (Nat.succ_ne_zero d))
    have w579870 : 0 < u ^ (d + 1) := pow_pos hu0 _
    rw [pow_add, mul_inv]
    have h1 : (u ^ (d + 1))⁻¹ * 100 ≤ 1 := by
      rw [inv_mul_le_iff₀ w579870]
      linarith
    calc (u ^ a)⁻¹ * (u ^ (d + 1))⁻¹ * 100 = (u ^ a)⁻¹ * ((u ^ (d + 1))⁻¹ * 100) := by ring
      _ ≤ (u ^ a)⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (hp a)
      _ = (u ^ a)⁻¹ := mul_one _
  have w788951 : ∀ a b k : ℕ, a + b = k → u ^ a * (u ^ k)⁻¹ = (u ^ b)⁻¹ := by
    intro a b k h
    subst h
    rw [pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hu0.ne'), one_mul]
  have w740289 : ∀ r : ℝ, 1 / 20000 ≤ r → T ^ (-r) ≤ 1 / 100 := by
    intro r hr
    have h1 : 100 ≤ T ^ r :=
      le_trans w850548 (by rw [w428303]; exact Real.rpow_le_rpow_of_exponent_le w857782 hr)
    rw [Real.rpow_neg w404670.le, one_div]
    exact inv_anti₀ (by norm_num) h1
  have w967578 : ∀ r : ℝ, 0 ≤ T ^ r := fun r => Real.rpow_nonneg w404670.le r
  have h0 : 0 ≤ h := le_trans (pow_nonneg w404670.le c) hh
  have w070823 : u ≤ T := by
    rw [w000959]
    exact le_self_pow₀ hu1 (by norm_num)
  have w133930 : 1 / T = (u ^ 20000)⁻¹ := by rw [w000959, one_div]
  have w854617 : Θ ^ 5 * Real.sqrt N ≤ u ^ 10 := by
    calc Θ ^ 5 * Real.sqrt N ≤ u ^ 5 * u ^ 5 :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) w573712 5) w708310 (Real.sqrt_nonneg _) (pow_nonneg hu0.le 5)
      _ = u ^ 10 := by ring
  have w112204 : u ^ 10 ≤ T := by
    rw [w000959]
    exact pow_le_pow_right₀ hu1 (by norm_num)
  have hu2 : 10000 ≤ u ^ 2 := by nlinarith
  rw [w408552 12000 (6 / 10) (by norm_num)] at ho'
  rw [w408552 19000 (19 / 20) (by norm_num), w408552 10000 (1 / 2) (by norm_num),
    w408552 18000 (9 / 10) (by norm_num)]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, w154330⟩
  · exact add_nonneg ho (hp _)
  · have := w424931 10000 12000 (by norm_num)
    have := w424931 10000 19000 (by norm_num)
    linarith [hp 19000, hp 12000]
  · exact add_nonneg (by linarith) (w967578 _)
  · have := w740289 ((1 / 3 : ℝ) ^ 5) (by norm_num)
    linarith
  · exact add_nonneg (by linarith) (w967578 _)
  · nlinarith [mul_nonneg h0 w404670.le]
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ w650868) w019475
  · linarith
  · exact add_nonneg (mul_nonneg (by linarith) hD) h0
  · nlinarith [mul_nonneg h0 (sub_nonneg.mpr (le_trans (by norm_num : (2 : ℝ) ≤ 100) (le_trans w850548 w070823)))]
  · exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg ho (hp _))) (by rw [w133930]; exact hp _)
  · have hsum : o + (u ^ 19000)⁻¹ ≤ 2 * (u ^ 12000)⁻¹ := by
      have := w424931 12000 19000 (by norm_num)
      linarith [hp 19000]
    have hs1 : Real.sqrt N * (o + (u ^ 19000)⁻¹) ≤ u ^ 5 * (2 * (u ^ 12000)⁻¹) :=
      mul_le_mul w708310 hsum (add_nonneg ho (hp _)) (pow_nonneg hu0.le 5)
    have e1 := w788951 5 11995 12000 (by norm_num)
    have hle : (2 * Θ) ^ 10 ≤ 1024 * u ^ 10 := by
      calc (2 * Θ) ^ 10 ≤ (2 * u) ^ 10 := pow_le_pow_left₀ (by linarith) (by linarith) 10
        _ = 1024 * u ^ 10 := by ring
    have w210513 : (1024 * u ^ 10)⁻¹ ≤ ((2 * Θ) ^ 10)⁻¹ := inv_anti₀ (pow_pos (by linarith) 10) hle
    have e2 : (1024 * u ^ 10)⁻¹ = 1024⁻¹ * (u ^ 10)⁻¹ := mul_inv _ _
    have s1 := w424931 10 11994 (by norm_num)
    have s2 := w424931 11994 11995 (by norm_num)
    have w624511 := w424931 10 19999 (by norm_num)
    have w886459 := w424931 19999 20000 (by norm_num)
    rw [w133930]
    have w694113 : u ^ 5 * (2 * (u ^ 12000)⁻¹) = 2 * (u ^ 5 * (u ^ 12000)⁻¹) := by ring
    linarith [hp 11995, hp 20000, hp 10]
  · exact add_nonneg (add_nonneg (by linarith) (w967578 _)) (w967578 _)
  · have := w740289 ((1 / 3 : ℝ) ^ 5) (by norm_num)
    have := w740289 ((1 / 3 : ℝ) ^ 6) (by norm_num)
    linarith
  · have hA : (2 * Θ) ^ 11 ≤ 2048 * u ^ 11 := by
      calc (2 * Θ) ^ 11 ≤ (2 * u) ^ 11 := pow_le_pow_left₀ (by linarith) (by linarith) 11
        _ = 2048 * u ^ 11 := by ring
    have hM' : (M : ℝ) ≤ u := le_trans hM w573712
    have hMN : (M : ℝ) * N ≤ (u ^ 6) ^ 2 := by
      calc (M : ℝ) * N ≤ u * u ^ 10 := mul_le_mul hM' w070485 (by linarith) hu0.le
        _ = u ^ 11 := by ring
        _ ≤ u ^ 12 := pow_le_pow_right₀ hu1 (by norm_num)
        _ = (u ^ 6) ^ 2 := by ring
    have hB : Real.sqrt ((M : ℝ) * N) ≤ u ^ 6 := by
      calc Real.sqrt ((M : ℝ) * N) ≤ Real.sqrt ((u ^ 6) ^ 2) := Real.sqrt_le_sqrt hMN
        _ = u ^ 6 := Real.sqrt_sq (pow_nonneg hu0.le 6)
    have hC : Real.log T ≤ u := le_trans w272055 w573712
    have w472866 : (2 * Θ) ^ 11 * Real.sqrt ((M : ℝ) * N) * Real.log T ≤ 2048 * u ^ 11 * u ^ 6 * u :=
      mul_le_mul (mul_le_mul hA hB (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg hu0.le 11)))
        hC w154330 (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu0.le 11)) (pow_nonneg hu0.le 6))
    have w430575 : 2048 * u ^ 11 * u ^ 6 * u = 2048 * u ^ 18 := by ring
    have w585436 : u ^ 10 ≤ u ^ 18 := pow_le_pow_right₀ hu1 (by norm_num)
    have w605438 : 10000 * u ^ 18 ≤ u ^ 20 := by
      calc 10000 * u ^ 18 ≤ u ^ 2 * u ^ 18 := mul_le_mul_of_nonneg_right hu2 (pow_nonneg hu0.le _)
        _ = u ^ 20 := by ring
    have w906638 : u ^ 20 ≤ T := by
      rw [w000959]
      exact pow_le_pow_right₀ hu1 (by norm_num)
    linarith [pow_nonneg hu0.le 18]
  · exact one_le_mul_of_one_le_of_one_le (le_trans (one_le_pow₀ w857782) hh) w857782
  · have w324854 : Real.sqrt N * (u ^ 19000)⁻¹ ≤ u ^ 5 * (u ^ 19000)⁻¹ :=
      mul_le_mul_of_nonneg_right w708310 (hp _)
    have e1 := w788951 5 18995 19000 (by norm_num)
    have s1 := w424931 18000 18995 (by norm_num)
    have s2 := w424931 18000 20000 (by norm_num)
    have w791868 : 2 / T = 2 * (u ^ 20000)⁻¹ := by rw [w000959]; ring
    have ex : Real.sqrt N * (o + (u ^ 19000)⁻¹) = Real.sqrt N * o + Real.sqrt N * (u ^ 19000)⁻¹ := by ring
    rw [w133930, w791868, ex]
    linarith [hp 18995, hp 20000]
  · have w141982 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have w814939 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hnl : (n : ℝ) * Real.log 2 ≤ 2 * u * 1 := mul_le_mul hn2 w141982 w814939 (by linarith)
    have w691098 : 250 ≤ u ^ 19 := by
      have : u ^ 2 ≤ u ^ 19 := pow_le_pow_right₀ hu1 (by norm_num)
      linarith
    have w814052 : 250 * u ≤ u ^ 20 := by
      calc 250 * u ≤ u ^ 19 * u := mul_le_mul_of_nonneg_right w691098 hu0.le
        _ = u ^ 20 := by ring
    have hC : Real.log T ≤ u := le_trans w272055 w573712
    linarith

end w920300.v599355.w134335.w803186
