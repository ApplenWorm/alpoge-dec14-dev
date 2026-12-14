module

public import P.M82504

@[expose] public section

open scoped BigOperators

noncomputable section

namespace w920300.Filter.w578975

open w883580

set_option maxHeartbeats 800000 in
theorem w326817 {T Θ θ I R P S ν C : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ) (w671688 : Θ ^ 3000 ≤ T)
    (w965683 : 0 ≤ θ) (hθ : θ ≤ 5 * Θ) (hI0 : 0 ≤ I) (hI : I ≤ 2 * Θ ^ 2) (w221876 : 0 ≤ R)
    (hP : 4 * R * T ^ 20 ≤ P) (hP0 : 0 < P) (hS0 : 0 ≤ S) (hS : S ≤ I * T ^ (1 / 1000 : ℝ))
    (w221587 : 0 ≤ ν) (hν : ν * Real.log 2 ≤ T ^ (1 / 1000 : ℝ) / 2) (w819175 : 0 ≤ C) (hC : C ≤ Θ) :
    I ≤ T ^ (1 / 1000 : ℝ) ∧ 0 ≤ I * R / P ∧ I * R / P ≤ 1 ∧
      θ * (T ^ (-((1 / 3 : ℝ) ^ 1)) * Real.sqrt I) + θ * 8 * w001460 (I * R / P) S +
          2 * (θ * Real.sqrt (I * (C * ν / T))) ≤ Θ ^ 10 * T ^ (-(1 / 81 : ℝ)) := by
  have w351974 : (16 : ℝ) ≤ T := by
    refine le_trans ?_ hT
    calc (16 : ℝ) ≤ 10 ^ 2 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  clear hT
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w404670 : 0 < T := by linarith
  have w650868 : 1 ≤ Θ := by linarith
  have w423507 : 0 ≤ Θ := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = T ^ (1 / 1000 : ℝ) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = T ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = I * R / P := ⟨_, rfl⟩
  rw [← hu] at hS hν ⊢
  rw [← hτ]
  have hu0 : 0 ≤ u := hu ▸ Real.rpow_nonneg w404670.le _
  have w307765 : 0 ≤ Q := hQ ▸ Real.rpow_nonneg w404670.le _
  have w195143 : u ^ 1000 = T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le,
      show (1 / 1000 : ℝ) * ((1000 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have w943554 : Q ^ 4 = T := by
    rw [hQ, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le,
      show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have w376242 : 2 ≤ Q := by
    have w306891 : (2 : ℝ) ^ 4 ≤ Q ^ 4 := by
      rw [w943554]; linarith
    exact (pow_le_pow_iff_left₀ (by norm_num) w307765 (by norm_num)).1 w306891
  have w146387 : 1 ≤ Q := by linarith
  have w332728 : 0 < Q := by linarith
  have w573712 : Θ ^ 3 ≤ u := by
    refine (pow_le_pow_iff_left₀ (pow_nonneg w423507 3) hu0 (n := 1000) (by norm_num)).1 ?_
    calc (Θ ^ 3) ^ 1000 = Θ ^ 3000 := by ring
      _ ≤ T := w671688
      _ = u ^ 1000 := w195143.symm
  have w565316 : u ≤ Q := by
    refine (pow_le_pow_iff_left₀ hu0 w307765 (n := 1000) (by norm_num)).1 ?_
    rw [w195143, ← w943554]
    exact pow_le_pow_right₀ w146387 (by norm_num)
  have hu3 : u ^ 3 ≤ Q ^ 2 := by
    refine (pow_le_pow_iff_left₀ (pow_nonneg hu0 3) (pow_nonneg w307765 2) (n := 1000) (by norm_num)).1 ?_
    calc (u ^ 3) ^ 1000 = (u ^ 1000) ^ 3 := by ring
      _ = Q ^ 12 := by rw [w195143, ← w943554]; ring
      _ ≤ Q ^ 2000 := pow_le_pow_right₀ w146387 (by norm_num)
      _ = (Q ^ 2) ^ 1000 := by ring
  have w261527 : I ≤ Θ ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg Θ) (show (0 : ℝ) ≤ Θ - 2 by linarith)]
  have w593586 : I ≤ u := w261527.trans w573712
  have hIQ : I ≤ Q := w593586.trans w565316
  have w551961 : 0 ≤ τ := hτ ▸ div_nonneg (mul_nonneg hI0 w221876) hP0.le
  have w493388 : τ * (4 * T ^ 20) ≤ I := by
    rw [hτ, div_mul_eq_mul_div, div_le_iff₀ hP0]
    nlinarith [mul_le_mul_of_nonneg_left hP hI0]
  have hW : 4 * (τ * Q ^ 79) ≤ 1 := by
    have h1 : Q * (4 * (τ * Q ^ 79)) ≤ Q * 1 := by
      have e : τ * (4 * T ^ 20) = Q * (4 * (τ * Q ^ 79)) := by rw [← w943554]; ring
      linarith
    exact le_of_mul_le_mul_left h1 w332728
  have w547309 : 0 ≤ τ * Q ^ 79 := mul_nonneg w551961 (pow_nonneg w307765 79)
  have w727537 : τ ≤ τ * Q ^ 79 := le_mul_of_one_le_right w551961 (one_le_pow₀ w146387)
  have w181020 : S ≤ Q ^ 2 := by
    have : I * u ≤ Q * Q := mul_le_mul hIQ w565316 hu0 w307765
    nlinarith
  have w438600 : τ * S * Q ^ 4 ≤ 1 := by
    have h1 : τ * S * Q ^ 4 ≤ τ * Q ^ 2 * Q ^ 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w181020 w551961) (pow_nonneg w307765 4)
    have h2 : τ * Q ^ 2 * Q ^ 4 ≤ τ * Q ^ 79 := by
      rw [mul_assoc, ← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w146387 (by norm_num)) w551961
    linarith
  have ha0 : 0 ≤ τ ^ ((3 : ℝ) / 4) := Real.rpow_nonneg w551961 _
  have ha4 : (τ ^ ((3 : ℝ) / 4)) ^ 4 = τ ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul w551961,
      show (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have w468052 : τ ^ ((3 : ℝ) / 4) * Q ^ 4 ≤ 1 := by
    have h : (τ ^ ((3 : ℝ) / 4) * Q ^ 4) ^ 4 ≤ 1 ^ 4 := by
      calc (τ ^ ((3 : ℝ) / 4) * Q ^ 4) ^ 4 = τ ^ 3 * Q ^ 16 := by rw [mul_pow, ha4]; ring
        _ ≤ τ ^ 3 * Q ^ 237 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w146387 (by norm_num)) (pow_nonneg w551961 3)
        _ = (τ * Q ^ 79) ^ 3 := by ring
        _ ≤ 1 := pow_le_one₀ w547309 (by linarith)
        _ = 1 ^ 4 := by norm_num
    exact (pow_le_pow_iff_left₀ (mul_nonneg ha0 (pow_nonneg w307765 4)) zero_le_one (by norm_num)).1 h
  have hk : w001460 τ S ≤ 1 / Q := by
    have hx : (3 * τ ^ ((3 : ℝ) / 4) + τ * S) * Q ^ 2 ≤ 1 := by
      have h4 : (3 * τ ^ ((3 : ℝ) / 4) + τ * S) * Q ^ 4 ≤ 4 := by
        have e : (3 * τ ^ ((3 : ℝ) / 4) + τ * S) * Q ^ 4
            = 3 * (τ ^ ((3 : ℝ) / 4) * Q ^ 4) + τ * S * Q ^ 4 := by ring
        linarith
      have w518909 : 4 ≤ Q ^ 2 := by nlinarith
      have h5 : Q ^ 2 * ((3 * τ ^ ((3 : ℝ) / 4) + τ * S) * Q ^ 2) ≤ Q ^ 2 * 1 := by
        have e : Q ^ 2 * ((3 * τ ^ ((3 : ℝ) / 4) + τ * S) * Q ^ 2)
            = (3 * τ ^ ((3 : ℝ) / 4) + τ * S) * Q ^ 4 := by ring
        linarith
      exact le_of_mul_le_mul_left h5 (by positivity)
    unfold w001460
    calc Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * S) ≤ Real.sqrt ((1 / Q) ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
          exact hx
      _ = 1 / Q := Real.sqrt_sq (by positivity)
  have w463900 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have w877518 : ν ≤ u := by nlinarith [mul_le_mul_of_nonneg_left w463900.le w221587]
  have w792005 : C ≤ u := by
    have : Θ ≤ Θ ^ 3 := le_self_pow₀ w650868 (by norm_num)
    linarith
  have h3 : Real.sqrt (I * (C * ν / T)) ≤ 1 / Q := by
    have w030685 : I * C * ν ≤ Q ^ 2 := by
      have h1 : I * C * ν ≤ u * u * u :=
        mul_le_mul (mul_le_mul w593586 w792005 w819175 hu0) w877518 w221587 (mul_nonneg hu0 hu0)
      have e : u * u * u = u ^ 3 := by ring
      linarith
    have hx : I * (C * ν / T) ≤ (1 / Q) ^ 2 := by
      rw [div_pow, one_pow, ← w943554, show I * (C * ν / Q ^ 4) = (I * C * ν) / Q ^ 4 by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      calc I * C * ν * Q ^ 2 ≤ Q ^ 2 * Q ^ 2 := mul_le_mul_of_nonneg_right w030685 (sq_nonneg Q)
        _ = 1 * Q ^ 4 := by ring
    calc Real.sqrt (I * (C * ν / T)) ≤ Real.sqrt ((1 / Q) ^ 2) := Real.sqrt_le_sqrt hx
      _ = 1 / Q := Real.sqrt_sq (by positivity)
  have w939158 : Real.sqrt I ≤ 2 * Θ := by
    calc Real.sqrt I ≤ Real.sqrt ((2 * Θ) ^ 2) := Real.sqrt_le_sqrt (by
          have e : (2 * Θ) ^ 2 = 4 * Θ ^ 2 := by ring
          have := sq_nonneg Θ
          linarith)
      _ = 2 * Θ := Real.sqrt_sq (by linarith)
  have w578721 : T ^ (-(1 / 4 : ℝ)) = 1 / Q := by rw [hQ, Real.rpow_neg w404670.le, inv_eq_one_div]
  have h13 : T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ 1 / Q := by
    rw [← w578721]; exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w592849 : 1 / Q ≤ T ^ (-(1 / 81 : ℝ)) := by
    rw [← w578721]; exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have he0 : 0 ≤ 1 / Q := by positivity
  refine ⟨w593586, w551961, by linarith, ?_⟩
  have w747348 : θ * (T ^ (-((1 / 3 : ℝ) ^ 1)) * Real.sqrt I) ≤ (5 * Θ) * (1 / Q * (2 * Θ)) :=
    mul_le_mul hθ (mul_le_mul h13 w939158 (Real.sqrt_nonneg _) he0)
      (mul_nonneg (Real.rpow_nonneg w404670.le _) (Real.sqrt_nonneg _)) (by linarith)
  have w583709 : θ * 8 * w001460 τ S ≤ (5 * Θ) * 8 * (1 / Q) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hθ (by norm_num)) hk (Real.sqrt_nonneg _) (by linarith)
  have w462446 : 2 * (θ * Real.sqrt (I * (C * ν / T))) ≤ 2 * ((5 * Θ) * (1 / Q)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hθ h3 (Real.sqrt_nonneg _) (by linarith)) (by norm_num)
  have w264636 : 10 * Θ ^ 2 + 50 * Θ ≤ Θ ^ 10 := by
    have w155282 : Θ ≤ Θ ^ 2 := by
      calc Θ = Θ * 1 := (mul_one Θ).symm
        _ ≤ Θ * Θ := mul_le_mul_of_nonneg_left w650868 w423507
        _ = Θ ^ 2 := (sq Θ).symm
    have w428898 : (60 : ℝ) ≤ Θ ^ 8 := le_trans (by linarith) (le_self_pow₀ w650868 (by norm_num))
    have h1 : 60 * Θ ^ 2 ≤ Θ ^ 8 * Θ ^ 2 := mul_le_mul_of_nonneg_right w428898 (sq_nonneg Θ)
    have e : Θ ^ 10 = Θ ^ 8 * Θ ^ 2 := by ring
    linarith only [h1, e, w155282]
  have hfin : (10 * Θ ^ 2 + 50 * Θ) * (1 / Q) ≤ Θ ^ 10 * (1 / Q) := mul_le_mul_of_nonneg_right w264636 he0
  have hlast : Θ ^ 10 * (1 / Q) ≤ Θ ^ 10 * T ^ (-(1 / 81 : ℝ)) :=
    mul_le_mul_of_nonneg_left w592849 (pow_nonneg w423507 10)
  linarith only [w747348, w583709, w462446, hfin, hlast]

end w920300.Filter.w578975
