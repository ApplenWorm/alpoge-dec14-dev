module

public import Mathlib

@[expose] public section

noncomputable section

namespace w920300.v599355.w134335.w803186

theorem w545647 {T h Θ N z D ε S C : ℝ} {n M c c₀ : ℕ} (hc : 20000 ≤ c) (hc₀ : 2 * c₀ + 1 ≤ c)
    (hT : (100 : ℝ) ^ c ≤ T) (hΘ : 100 ≤ Θ) (w671688 : Θ ^ c ≤ T) (hh : T ^ c ≤ h)
    (hN1 : 1 ≤ N) (w690640 : N ≤ T ^ (1 / 2000 : ℝ)) (hM1 : 1 ≤ (M : ℝ)) (hM : (M : ℝ) ≤ Θ)
    (w922698 : Real.log 2 ≤ z) (hz : z ≤ Θ) (hn : (n : ℝ) ≤ 2 * T ^ (1 / (c : ℝ)))
    (w916902 : c * Real.log (h * T) ≤ n) (hD : 0 ≤ D) (w393929 : N * D ≤ h * T / 2) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 4)
    (hS : 0 ≤ S) (hSM : S ≤ M * n) (hC : 70 ≤ C) :
    (N * D + h) - N * (h * S * (z - 5 * n * Real.log 2 - (2 * c₀ + 1) * Real.log (h * T))) +
        (M : ℝ) * N * h * (20 * (2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) * n * z ^ 2 + 10 / z)
        ≤ (h * T) ^ 2 / 10 ^ 9 ∧
      (N * D + h) - N * (h * S * (z - 5 * n * Real.log 2 - (2 * c₀ + 1) * Real.log (h * T))) +
        (M : ℝ) * N * h * (20 * (2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) * n * z ^ 2 + 10 / z) +
        T ^ 6 * Real.log ((h * T) ^ 2) ≤ N * D - N * h * S * z + C * h * M * N * (n ^ 2 + ε * n * z ^ 2 + 1) := by
  have hc0 : (20000 : ℝ) ≤ c := by exact_mod_cast hc
  have w715732 : (100 : ℝ) ^ (20000 : ℕ) ≤ T := le_trans (pow_le_pow_right₀ (by norm_num) hc) hT
  have w857782 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) w715732
  have w404670 : (0 : ℝ) < T := lt_of_lt_of_le zero_lt_one w857782
  set s : ℝ := T ^ ((20000 : ℝ)⁻¹) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg w404670.le _
  have w941848 : s ^ (20000 : ℕ) = T := by
    simpa only [Nat.cast_ofNat] using Real.rpow_inv_natCast_pow w404670.le (n := 20000) (by norm_num)
  have w245923 : 100 ≤ s := by
    have e : ((100 : ℝ) ^ (20000 : ℕ)) ^ ((20000 : ℝ)⁻¹) = 100 := by
      simpa only [Nat.cast_ofNat] using Real.pow_rpow_inv_natCast (by norm_num : (0 : ℝ) ≤ 100) (n := 20000) (by norm_num)
    have := Real.rpow_le_rpow (by positivity) w715732 (by norm_num : (0 : ℝ) ≤ (20000 : ℝ)⁻¹)
    rwa [e] at this
  clear w715732
  have hs1 : 1 ≤ s := by linarith
  have hcpos : (0 : ℝ) < c := by linarith
  have hu : T ^ (1 / (c : ℝ)) ≤ s :=
    Real.rpow_le_rpow_of_exponent_le w857782 (by rw [one_div]; exact inv_anti₀ (by norm_num) hc0)
  have w423507 : 0 ≤ Θ := by linarith
  have w076920 : c ≠ 0 := by omega
  have w876940 : Θ ≤ s := by
    have e := Real.pow_rpow_inv_natCast w423507 w076920
    have h' := Real.rpow_le_rpow (pow_nonneg w423507 c) w671688 (inv_nonneg.2 hcpos.le)
    rw [e] at h'
    exact h'.trans (by rw [← one_div]; exact hu)
  have hn2 : (n : ℝ) ≤ 2 * s := hn.trans (by linarith)
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hMs : (M : ℝ) ≤ s := hM.trans w876940
  have w333658 : 0 < z := lt_of_lt_of_le (Real.log_pos (by norm_num)) w922698
  have hzs : z ≤ s := hz.trans w876940
  have w679712 : N ≤ s ^ 10 := by
    have e : T ^ (1 / 2000 : ℝ) = s ^ (10 : ℕ) := by
      rw [hs, ← Real.rpow_mul_natCast w404670.le]; norm_num
    rw [e] at w690640; exact w690640
  have w151058 : s ^ 15 ≤ T := by rw [← w941848]; exact pow_le_pow_right₀ hs1 (by norm_num)
  have w830969 : 114 * s ^ 14 ≤ T := by
    have w385473 : s ^ 16 ≤ T := by rw [← w941848]; exact pow_le_pow_right₀ hs1 (by norm_num)
    have e : s ^ 16 = s ^ 2 * s ^ 14 := by ring
    have e2 : s ^ 2 = s * s := by ring
    have h2 : (100 : ℝ) * 100 ≤ s * s := mul_le_mul w245923 w245923 (by norm_num) hs0
    have := mul_le_mul_of_nonneg_right (show (10000 : ℝ) ≤ s ^ 2 by linarith) (pow_nonneg hs0 14)
    linarith [pow_nonneg hs0 14]
  have w102513 : (10 : ℝ) ^ 9 ≤ T := by
    have h5 : (100 : ℝ) ^ 5 ≤ s ^ 5 := pow_le_pow_left₀ (by norm_num) w245923 5
    have w095809 : s ^ 5 ≤ T := by rw [← w941848]; exact pow_le_pow_right₀ hs1 (by norm_num)
    norm_num at h5; linarith
  have w566638 : 4 * s ≤ T := by
    have : s ^ 2 ≤ T := by rw [← w941848]; exact pow_le_pow_right₀ hs1 (by norm_num)
    have e : s * s = s ^ 2 := by ring
    have := mul_le_mul_of_nonneg_right w245923 hs0
    linarith
  have w236722 : (1 : ℝ) ≤ T ^ c := one_le_pow₀ w857782
  have w420040 : 1 ≤ h := w236722.trans hh
  have w767044 : 0 < h := by linarith
  have w122025 : T ^ 7 ≤ h := (pow_le_pow_right₀ w857782 (by omega)).trans hh
  have w306346 : 1 ≤ h * T := one_le_mul_of_one_le_of_one_le w420040 w857782
  have w262360 : 0 ≤ Real.log (h * T) := Real.log_nonneg w306346
  have hc1 : (1 : ℝ) ≤ c := by linarith
  have w452441 : Real.log (h * T) ≤ n := le_trans (le_mul_of_one_le_left w262360 hc1) w916902
  have w673175 : ((2 * c₀ + 1 : ℕ) : ℝ) ≤ c := by exact_mod_cast hc₀
  push_cast at w673175
  have w120066 : (2 * c₀ + 1 : ℝ) * Real.log (h * T) ≤ n :=
    le_trans (mul_le_mul_of_nonneg_right w673175 w262360) w916902
  have w203211 : Real.log ((h * T) ^ 2) = 2 * Real.log (h * T) := by rw [Real.log_pow]; push_cast; ring
  have w852349 : T ^ 6 * Real.log ((h * T) ^ 2) ≤ h := by
    rw [w203211]
    have h1 : T ^ 6 * (2 * Real.log (h * T)) ≤ T ^ 6 * T := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    have h2 : T ^ 6 * T = T ^ 7 := by ring
    linarith
  have w079641 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have w585468 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 5 * n * Real.log 2 + (2 * c₀ + 1) * Real.log (h * T) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by
    have : (0 : ℝ) ≤ 2 * c₀ + 1 := by positivity
    have := mul_nonneg this w262360
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) w143865) (by linarith : (0 : ℝ) ≤ Real.log 2)
    rw [hP]; linarith
  have w460004 : P ≤ 5 * n := by
    have e : 5 * (n : ℝ) * Real.log 2 = (n : ℝ) * (5 * Real.log 2) := by ring
    have := mul_le_mul_of_nonneg_left (show 5 * Real.log 2 ≤ 4 by linarith) w143865
    rw [hP]; linarith
  have w713283 : 0 ≤ (M : ℝ) * N := by positivity
  have hB : N * h * S * P ≤ 5 * (M * N * h * n ^ 2) := by
    have e1 : S * P ≤ (M * n) * (5 * n) := mul_le_mul hSM w460004 hP0 (by positivity)
    have e2 : N * h * (S * P) ≤ N * h * ((M * n) * (5 * n)) := mul_le_mul_of_nonneg_left e1 (by positivity)
    ring_nf at e2 ⊢; linarith
  have w337467 : T ^ (-((1 / 3 : ℝ) ^ 5)) ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) :=
    Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w439291 : T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ (s ^ 27)⁻¹ := by
    calc T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ T ^ ((20000 : ℝ)⁻¹ * (-27)) :=
          Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = (s ^ 27)⁻¹ := by rw [Real.rpow_mul w404670.le, ← hs, Real.rpow_neg hs0]; simp
  have w634409 : 0 ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_nonneg w404670.le _
  have w219450 : 0 ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) := Real.rpow_nonneg w404670.le _
  have hnz : (n : ℝ) * z ^ 2 ≤ 2 * s ^ 3 := by
    have : z ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ w333658.le hzs 2
    have := mul_le_mul hn2 this (by positivity) (by positivity)
    have e : 2 * s * s ^ 2 = 2 * s ^ 3 := by ring
    linarith
  have w924035 : 0 ≤ (n : ℝ) * z ^ 2 := by positivity
  have h80 : 80 * s ^ 3 ≤ s ^ 27 := by
    have w777271 : 100 ≤ s ^ 24 := le_trans w245923 (le_self_pow₀ hs1 (by norm_num))
    have e : s ^ 27 = s ^ 3 * s ^ 24 := by ring
    have := mul_le_mul_of_nonneg_left w777271 (pow_nonneg hs0 3)
    linarith [pow_nonneg hs0 3]
  have w740289 : 20 * (T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) * (n * z ^ 2) ≤ 1 := by
    have w836159 : 0 < s ^ 27 := by positivity
    have a1 : 20 * (T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) ≤ 40 * (s ^ 27)⁻¹ := by linarith
    have a2 := mul_le_mul a1 hnz w924035 (by positivity)
    have a3 : 40 * (s ^ 27)⁻¹ * (2 * s ^ 3) = 80 * s ^ 3 / s ^ 27 := by field_simp; ring
    have w560602 : 80 * s ^ 3 / s ^ 27 ≤ 1 := (div_le_one w836159).2 h80
    linarith
  have w078838 : 10 / z ≤ 15 := by rw [div_le_iff₀ w333658]; linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 20 * (2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) * n * z ^ 2 + 10 / z :=
    ⟨_, rfl⟩
  have hA' : A ≤ 40 * ε * (n * z ^ 2) + 16 := by
    have : A = 40 * ε * (n * z ^ 2) + 20 * (T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) * (n * z ^ 2) + 10 / z := by
      rw [hA]; ring
    linarith
  have hK0 : 0 ≤ (M : ℝ) * N * h := by positivity
  have hKA : (M : ℝ) * N * h * A ≤ (M : ℝ) * N * h * (40 * ε * (n * z ^ 2) + 16) := mul_le_mul_of_nonneg_left hA' hK0
  have w382148 : h ≤ (M : ℝ) * N * h := by
    have := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hM1 hN1) w767044.le
    linarith
  have w354342 : (N * D + h) - N * (h * S * (z - 5 * n * Real.log 2 - (2 * c₀ + 1) * Real.log (h * T))) +
      (M : ℝ) * N * h * (20 * (2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) * n * z ^ 2 + 10 / z) =
        N * D - N * h * S * z + h + N * h * S * P + (M : ℝ) * N * h * A := by
    rw [hP, hA]; ring
  constructor
  · rw [w354342]
    have w660186 : 5 * (n : ℝ) ^ 2 + 10 * (n * z ^ 2) + 17 ≤ 57 * s ^ 3 := by
      have : (n : ℝ) ^ 2 ≤ 4 * s ^ 2 := by
        have := pow_le_pow_left₀ w143865 hn2 2
        have e : (2 * s) ^ 2 = 4 * s ^ 2 := by ring
        linarith
      have : s ^ 2 ≤ s ^ 3 := pow_le_pow_right₀ hs1 (by norm_num)
      have : (1 : ℝ) ≤ s ^ 3 := one_le_pow₀ hs1
      linarith
    have hMN : (M : ℝ) * N ≤ s * s ^ 10 := mul_le_mul hMs w679712 (by linarith) hs0
    have w096747 : 0 ≤ 5 * (n : ℝ) ^ 2 + 10 * (n * z ^ 2) + 17 := by positivity
    have w728137 : (M : ℝ) * N * (5 * n ^ 2 + 10 * (n * z ^ 2) + 17) ≤ (s * s ^ 10) * (57 * s ^ 3) :=
      mul_le_mul hMN w660186 w096747 (by positivity)
    have w689457 : (M : ℝ) * N * (5 * n ^ 2 + 10 * (n * z ^ 2) + 17) ≤ T / 2 := by
      have : (s * s ^ 10) * (57 * s ^ 3) = 57 * s ^ 14 := by ring
      linarith
    have w515419 := mul_le_mul_of_nonneg_left w689457 w767044.le
    have w441592 : ε * (n * z ^ 2) ≤ 1 / 4 * (n * z ^ 2) := mul_le_mul_of_nonneg_right hε' w924035
    have w712974 : 0 ≤ N * h * S * z := by positivity
    have w646872 : h * T ≤ (h * T) ^ 2 / 10 ^ 9 := by
      rw [le_div_iff₀ (by norm_num), sq]
      exact mul_le_mul_of_nonneg_left (le_trans w102513 (le_mul_of_one_le_left w404670.le w420040)) (by positivity)
    have w763817 : (M : ℝ) * N * h * (ε * (n * z ^ 2)) ≤ (M : ℝ) * N * h * (1 / 4 * (n * z ^ 2)) :=
      mul_le_mul_of_nonneg_left w441592 hK0
    ring_nf at w393929 w712974 hB hKA w763817 w382148 w515419 w646872 ⊢
    linarith
  · rw [w354342]
    have w966046 : 0 ≤ (n : ℝ) ^ 2 + ε * n * z ^ 2 + 1 := by positivity
    have hCK : 70 * (h * M * N * (n ^ 2 + ε * n * z ^ 2 + 1)) ≤ C * (h * M * N * (n ^ 2 + ε * n * z ^ 2 + 1)) :=
      mul_le_mul_of_nonneg_right hC (by positivity)
    have hK1 : (M : ℝ) * N * h * (n ^ 2) ≥ 0 := by positivity
    have hK2 : (M : ℝ) * N * h * (ε * (n * z ^ 2)) ≥ 0 := by positivity
    ring_nf at w852349 hB hKA w382148 hCK hK1 hK2 hK0 ⊢
    linarith

end w920300.v599355.w134335.w803186
