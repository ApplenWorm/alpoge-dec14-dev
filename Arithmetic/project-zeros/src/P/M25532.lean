module

public import Mathlib

@[expose] public section

noncomputable section

namespace w920300.v599355.w134335.w803186

private theorem w693285 {x E e A B s C : ℝ} (hx : 0 ≤ x) (hE : 0 ≤ E) (hA : A ≤ s * B)
    (hB : 0 ≤ B) (hs : 0 ≤ s) (w036893 : s * E ≤ e) (hC : 2 * s ≤ C) :
    (2 * x + E) * A ≤ (C * x + e) * B := by
  calc (2 * x + E) * A ≤ (2 * x + E) * (s * B) := mul_le_mul_of_nonneg_left hA (by positivity)
    _ = (2 * s * x + s * E) * B := by ring
    _ ≤ (C * x + e) * B :=
        mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_right hC hx]) hB

private theorem w048783 {T Θ N C : ℝ} {M : ℕ} (w857782 : 1 ≤ T) (hΘ : 100 ≤ Θ) (hN1 : 1 ≤ N)
    (hM : (M : ℝ) ≤ Θ) (w272055 : Real.log T ≤ Θ) (hC : 15 ≤ C) :
    2 * (Θ ^ 5 * Real.sqrt N) + (2 * Θ) ^ 11 * Real.sqrt ((M : ℝ) * N) * Real.log T + 1 / T ≤
      Θ ^ C * N := by
  have w404670 : 0 < T := by linarith
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w423507 : (0 : ℝ) ≤ Θ := by linarith
  have w595136 : (0 : ℝ) ≤ N := by linarith
  have hsN : Real.sqrt N ≤ N := by
    calc Real.sqrt N ≤ Real.sqrt (N ^ 2) := Real.sqrt_le_sqrt (le_self_pow₀ hN1 (by norm_num))
      _ = N := Real.sqrt_sq w595136
  have w920972 : 0 ≤ Θ * N := mul_nonneg w423507 w595136
  have w854617 : 1 ≤ Θ * N := by
    have h := mul_le_mul w650868 hN1 zero_le_one w423507
    linarith
  have w541039 : Real.sqrt ((M : ℝ) * N) ≤ Θ * N := by
    calc Real.sqrt ((M : ℝ) * N) ≤ Real.sqrt ((Θ * N) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [mul_le_mul_of_nonneg_right hM w595136,
            mul_le_mul_of_nonneg_left w854617 w920972])
      _ = Θ * N := Real.sqrt_sq w920972
  have w565757 : 0 ≤ Real.log T := Real.log_nonneg w857782
  have w133930 : 1 / T ≤ N := by
    rw [div_le_iff₀ w404670]
    have h := mul_le_mul hN1 w857782 zero_le_one w595136
    linarith
  have w039721 : (0 : ℝ) ≤ (2 * Θ) ^ 11 := pow_nonneg (by linarith) 11
  have ha := mul_le_mul_of_nonneg_left hsN (pow_nonneg w423507 5)
  have hb : (2 * Θ) ^ 11 * Real.sqrt ((M : ℝ) * N) * Real.log T ≤ (2 * Θ) ^ 11 * (Θ * N) * Θ :=
    mul_le_mul (mul_le_mul_of_nonneg_left w541039 w039721) w272055 w565757 (mul_nonneg w039721 w920972)
  have w440575 : Θ ^ 15 ≤ Θ ^ C := by
    have h := Real.rpow_le_rpow_of_exponent_le w650868 hC
    rwa [show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  have w682313 : Θ ^ 5 ≤ Θ ^ 13 := pow_le_pow_right₀ w650868 (by norm_num)
  have p0 : 1 ≤ Θ ^ 13 := one_le_pow₀ w650868
  have p2 : 10000 ≤ Θ ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 2
    norm_num at h
    linarith
  have hPN : 0 ≤ Θ ^ 13 * N := mul_nonneg (zero_le_one.trans p0) w595136
  have key : 2 * (Θ ^ 5 * N) + (2 * Θ) ^ 11 * (Θ * N) * Θ + N ≤ Θ ^ 15 * N := by
    have e1 : (2 * Θ) ^ 11 * (Θ * N) * Θ = 2048 * (Θ ^ 13 * N) := by ring
    have e2 : Θ ^ 15 * N = Θ ^ 2 * (Θ ^ 13 * N) := by ring
    rw [e1, e2]
    linarith [mul_le_mul_of_nonneg_right w682313 w595136, mul_le_mul_of_nonneg_right p0 w595136,
      mul_le_mul_of_nonneg_right p2 hPN]
  calc _ ≤ 2 * (Θ ^ 5 * N) + (2 * Θ) ^ 11 * (Θ * N) * Θ + N := by linarith
    _ ≤ Θ ^ 15 * N := key
    _ ≤ Θ ^ C * N := mul_le_mul_of_nonneg_right w440575 w595136

private theorem w739991 {T Θ : ℝ} {c : ℕ} (hc : 20000 ≤ c) (w857782 : 1 ≤ T) (hΘ : 100 ≤ Θ)
    (w671688 : Θ ^ c ≤ T) : (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) := by
  have w404670 : 0 < T := by linarith
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w423507 : (0 : ℝ) ≤ Θ := by linarith
  have hu : Θ ^ 20 ≤ T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 20) ^ 1000 ≤ (T ^ (1 / 1000 : ℝ)) ^ 1000 := by
      rw [← pow_mul, ← Real.rpow_natCast (T ^ (1 / 1000 : ℝ)), ← Real.rpow_mul w404670.le]
      have h3 : (1 / 1000 : ℝ) * ((1000 : ℕ) : ℝ) = 1 := by norm_num
      rw [h3, Real.rpow_one]
      exact (pow_le_pow_right₀ w650868 (by omega)).trans w671688
    exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg w404670.le _) h1
  have h2 : (2 * Θ) ^ 10 ≤ Θ ^ 20 := by
    have w209487 : 2 * Θ ≤ Θ ^ 2 := by
      have h := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ Θ) w423507
      linarith
    calc (2 * Θ) ^ 10 ≤ (Θ ^ 2) ^ 10 := pow_le_pow_left₀ (by linarith) w209487 10
      _ = Θ ^ 20 := by rw [← pow_mul]
  have w354342 : (1 / 1000 : ℝ) + -(1 / 4 : ℝ) ≤ -((1 / 3 : ℝ) ^ 6) := by norm_num
  calc (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ)) ≤ T ^ (1 / 1000 : ℝ) * T ^ (-(1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right (h2.trans hu) (Real.rpow_nonneg w404670.le _)
    _ = T ^ ((1 / 1000 : ℝ) + -(1 / 4 : ℝ)) := (Real.rpow_add w404670 _ _).symm
    _ ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) := Real.rpow_le_rpow_of_exponent_le w857782 w354342

private theorem w687832 {T w176945 : ℝ} {c : ℕ} (hT : (100 : ℝ) ^ c ≤ T)
    (w982931 : 1000 * Real.sqrt w176945 ≤ c) :
    3 * Real.sqrt w176945 * T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) := by
  have w857782 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have w404670 : 0 < T := by linarith
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have w951782 : 6 * Real.log 2 ≤ Real.log 100 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 6) (by norm_num : (2 : ℝ) ^ 6 ≤ 100)
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have w180663 : (c : ℝ) * Real.log 100 ≤ Real.log T := by
    have h := Real.log_le_log (by positivity) hT
    rwa [Real.log_pow] at h
  have hw : 3 * Real.sqrt w176945 ≤ T ^ (26 / 19683 : ℝ) := by
    rw [Real.rpow_def_of_pos w404670]
    have h := Real.add_one_le_exp (Real.log T * (26 / 19683))
    linarith [mul_le_mul_of_nonneg_left w951782 hc0,
      mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hc0]
  have w354342 : -((1 / 3 : ℝ) ^ 9) = -((1 / 3 : ℝ) ^ 6) + 26 / 19683 := by norm_num
  rw [w354342, Real.rpow_add w404670, mul_comm (T ^ (-((1 / 3 : ℝ) ^ 6)))]
  exact mul_le_mul_of_nonneg_right hw (Real.rpow_nonneg w404670.le _)

theorem w249020 {T Θ N ε δ C w176945 : ℝ} {M M₁ c : ℕ} (hc : 20000 ≤ c) (hT : (100 : ℝ) ^ c ≤ T)
    (hΘ : 100 ≤ Θ) (w671688 : Θ ^ c ≤ T) (hN1 : 1 ≤ N) (hM : (M : ℝ) ≤ Θ) (hM₁ : 1 ≤ (M₁ : ℝ))
    (hKc : 0 < w176945) (w315479 : (M : ℝ) ≤ w176945 * M₁) (w272055 : Real.log T ≤ Θ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hC : 15 ≤ C) (hCK : 2 * Real.sqrt w176945 ≤ C) (w982931 : 1000 * Real.sqrt w176945 ≤ c) :
    2 * (Θ ^ 5 * Real.sqrt N) + (2 * Θ) ^ 11 * Real.sqrt ((M : ℝ) * N) * Real.log T + 1 / T ≤ Θ ^ C * N ∧
    ((2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) + (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ))) *
        Real.sqrt ((M : ℝ) * N) ≤ (C * ε + T ^ (-((1 / 3 : ℝ) ^ 9))) * Real.sqrt ((M₁ : ℝ) * N) ∧
    (2 * δ + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) * Real.sqrt ((M : ℝ) * N) ≤
        (C * δ + T ^ (-((1 / 3 : ℝ) ^ 9))) * Real.sqrt ((M₁ : ℝ) * N) := by
  have w857782 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have w404670 : 0 < T := by linarith
  have w595136 : (0 : ℝ) ≤ N := by linarith
  have hsK : 0 ≤ Real.sqrt w176945 := Real.sqrt_nonneg w176945
  have hB0 : 0 ≤ Real.sqrt ((M₁ : ℝ) * N) := Real.sqrt_nonneg _
  have hA : Real.sqrt ((M : ℝ) * N) ≤ Real.sqrt w176945 * Real.sqrt ((M₁ : ℝ) * N) := by
    rw [← Real.sqrt_mul hKc.le]
    apply Real.sqrt_le_sqrt
    linarith [mul_le_mul_of_nonneg_right w315479 w595136]
  have w008742 : 0 ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_nonneg w404670.le _
  have w132615 : 0 ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) := Real.rpow_nonneg w404670.le _
  have w925458 : T ^ (-((1 / 3 : ℝ) ^ 5)) ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) :=
    Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w966046 : 0 ≤ (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ)) :=
    mul_nonneg (pow_nonneg (by linarith) 10) (Real.rpow_nonneg w404670.le _)
  have hX := w739991 hc w857782 hΘ w671688
  have w596092 := w687832 hT w982931
  refine ⟨w048783 w857782 hΘ hN1 hM w272055 hC, ?_, ?_⟩
  · have hE : Real.sqrt w176945 * (T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6)) +
        (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ))) ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) := by
      have h := mul_le_mul_of_nonneg_left (show T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6)) +
        (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ)) ≤ 3 * T ^ (-((1 / 3 : ℝ) ^ 6)) by linarith) hsK
      linarith
    calc _ = (2 * ε + (T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6)) +
          (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ)))) * Real.sqrt ((M : ℝ) * N) := by ring
      _ ≤ _ := w693285 hε (by linarith) hA hB0 hsK hE hCK
  · have hE : Real.sqrt w176945 * (T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) ≤
        T ^ (-((1 / 3 : ℝ) ^ 9)) := by
      have h := mul_le_mul_of_nonneg_left (show T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))
        ≤ 3 * T ^ (-((1 / 3 : ℝ) ^ 6)) by linarith) hsK
      linarith
    calc _ = (2 * δ + (T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6)))) *
          Real.sqrt ((M : ℝ) * N) := by ring
      _ ≤ _ := w693285 hδ (by linarith) hA hB0 hsK hE hCK

end w920300.v599355.w134335.w803186
