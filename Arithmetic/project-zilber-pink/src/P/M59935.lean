module
public import P.M51577

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580.Field.v690086.w993584.w207960
open w883580

theorem w183099 {T h τ : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T) (w551961 : 0 ≤ τ) (hτ : τ ≤ (T ^ 1000)⁻¹) :
    w001460 τ h ≤ 2 * (T ^ 375)⁻¹ := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w735590 : 0 < T := by linarith
  have h1 : τ ^ ((3 : ℝ) / 4) ≤ (T ^ 750)⁻¹ := by
    calc τ ^ ((3 : ℝ) / 4) ≤ ((T ^ 1000)⁻¹) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow w551961 hτ (by norm_num)
      _ = (T ^ 750)⁻¹ := by
          rw [Real.inv_rpow (pow_pos w735590 1000).le, ← Real.rpow_natCast, ← Real.rpow_mul w735590.le,
            ← Real.rpow_natCast T 750]
          norm_num
  have h2 : τ * h ≤ (T ^ 750)⁻¹ := by
    calc τ * h ≤ (T ^ 1000)⁻¹ * T := mul_le_mul hτ hh h0 (inv_nonneg.mpr (pow_pos w735590 1000).le)
      _ ≤ (T ^ 750)⁻¹ := by
          rw [inv_mul_le_iff₀ (pow_pos w735590 1000)]
          have e : T ^ 1000 * (T ^ 750)⁻¹ = T ^ 250 := by
            rw [show T ^ 1000 = T ^ 250 * T ^ 750 by ring, mul_assoc,
              mul_inv_cancel₀ (pow_pos w735590 750).ne', mul_one]
          rw [e]
          exact le_self_pow₀ w857782 (by norm_num)
  have h3 : (2 * (T ^ 375)⁻¹) ^ 2 = 4 * (T ^ 750)⁻¹ := by
    rw [mul_pow, inv_pow, ← pow_mul]
    norm_num
  have h4 : 0 ≤ 2 * (T ^ 375)⁻¹ := by
    have := (pow_pos w735590 375).le
    positivity
  unfold w001460
  calc Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * h) ≤ Real.sqrt ((2 * (T ^ 375)⁻¹) ^ 2) :=
        Real.sqrt_le_sqrt (by rw [h3]; linarith)
    _ = 2 * (T ^ 375)⁻¹ := Real.sqrt_sq h4

theorem w877953 {w465045 T β P u : ℝ} (w533739 : 100 ≤ w465045) (hT : T = w465045 ^ 30) (hβ : 1 ≤ β)
    (w331395 : Real.log β ≤ T) (hP : 1 ≤ P) (w790002 : P ≤ w465045) (hu0 : 0 ≤ u) (hu : u ≤ 8 * P * β * T ^ 2) :
    Real.log (1 + u) ≤ T ^ 2 := by
  have w857782 : (1 : ℝ) ≤ w465045 := by linarith
  have w267885 : 0 < w465045 := by linarith
  have w814361 : 0 < β := by linarith
  have w577954 : w465045 ≤ T := by rw [hT]; exact le_self_pow₀ w857782 (by norm_num)
  have w404670 : 0 < T := by linarith
  have w944431 : 1 ≤ T ^ 2 := one_le_pow₀ (by linarith)
  have hX : 1 ≤ w465045 * β * T ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le w857782 hβ) w944431
  have hu' : u ≤ 8 * (w465045 * β * T ^ 2) := by
    calc u ≤ 8 * P * β * T ^ 2 := hu
      _ ≤ 8 * w465045 * β * T ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) w814361.le) (sq_nonneg T)
      _ = 8 * (w465045 * β * T ^ 2) := by ring
  have hle : 1 + u ≤ 16 * w465045 * β * T ^ 2 := by linarith
  have w463900 : Real.log (1 + u) ≤ Real.log (16 * w465045 * β * T ^ 2) :=
    Real.log_le_log (by linarith) hle
  have e : Real.log (16 * w465045 * β * T ^ 2) = Real.log (16 * w465045) + Real.log β + 2 * Real.log T := by
    rw [Real.log_mul (mul_pos (mul_pos (by norm_num) w267885) w814361).ne' (pow_pos w404670 2).ne',
      Real.log_mul (mul_pos (by norm_num) w267885).ne' w814361.ne', Real.log_pow]
    push_cast
    ring
  have a1 : Real.log (16 * w465045) ≤ 16 * T := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 16 * w465045 by linarith)
    linarith
  have a2 : Real.log T ≤ T := by
    have := Real.log_le_sub_one_of_pos w404670
    linarith
  have a3 : 19 * T ≤ T ^ 2 := by nlinarith
  linarith

theorem w964647 {w465045 T β : ℝ} (w533739 : 100 ≤ w465045) (hT : T = w465045 ^ 30) (hβ : 1 ≤ β) :
    0 ≤ Real.log (8 * β * T ^ 2) ∧ Real.log (8 * β * T ^ 2) ≤ Real.log (β * w465045 ^ 61) := by
  have w857782 : (1 : ℝ) ≤ w465045 := by linarith
  have w944431 : T ^ 2 = w465045 ^ 60 := by rw [hT]; ring
  have hY : 1 ≤ β * w465045 ^ 60 := one_le_mul_of_one_le_of_one_le hβ (one_le_pow₀ w857782)
  have hA : 1 ≤ 8 * β * T ^ 2 := by rw [w944431]; linarith
  refine ⟨Real.log_nonneg hA, Real.log_le_log (by linarith) ?_⟩
  have k := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ w465045 by linarith) (le_trans zero_le_one hY)
  rw [w944431]
  linarith

theorem w547326 {w465045 T β τ d P u Γ q q' : ℝ} {c : ℕ} (w533739 : 100 ≤ w465045) (hT : T = w465045 ^ 30) (hc : 1000 ≤ c)
    (w874779 : T ^ c ≤ β) (hτ : β⁻¹ ≤ τ) (w579870 : 0 ≤ d) (hd : d ≤ w465045) (hP : 1 ≤ P) (w790002 : P ≤ w465045) (hu0 : 0 ≤ u)
    (hu : u ≤ 8 * P * β * T ^ 2) (hΓ : (β * w465045) ^ 3 ≤ Γ) (hq' : 0 ≤ q') (hq : q' * Γ ≤ q) :
    d * u * q' / q ≤ τ / 4 ∧ d * u * q' / q ≤ (w465045 ^ 1000)⁻¹ := by
  have w857782 : (1 : ℝ) ≤ w465045 := by linarith
  have w267885 : 0 < w465045 := by linarith
  have w414016 : w465045 ≤ T := by rw [hT]; exact le_self_pow₀ w857782 (by norm_num)
  have w902941 : (1 : ℝ) ≤ T := by linarith
  have w404670 : 0 < T := by linarith
  have w646218 : T ^ 1000 ≤ β := le_trans (pow_le_pow_right₀ w902941 hc) w874779
  have w195375 : 1 ≤ β := le_trans (one_le_pow₀ w902941) w646218
  have w814361 : 0 < β := by linarith
  have w782111 : 0 < Γ := lt_of_lt_of_le (pow_pos (mul_pos w814361 w267885) 3) hΓ
  have hu' : u ≤ 8 * w465045 * β * T ^ 2 :=
    le_trans hu (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) w814361.le) (sq_nonneg T))
  have hdu : d * u / Γ ≤ 8 * T ^ 2 / β ^ 2 := by
    rw [div_le_div_iff₀ w782111 (pow_pos w814361 2)]
    calc d * u * β ^ 2 ≤ w465045 * (8 * w465045 * β * T ^ 2) * β ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hd hu' hu0 w267885.le) (sq_nonneg β)
      _ = 8 * T ^ 2 * (β ^ 3 * w465045 ^ 2) := by ring
      _ ≤ 8 * T ^ 2 * (β ^ 3 * w465045 ^ 3) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by norm_num)) (pow_pos w814361 3).le)
            (by positivity)
      _ = 8 * T ^ 2 * (β * w465045) ^ 3 := by ring
      _ ≤ 8 * T ^ 2 * Γ := mul_le_mul_of_nonneg_left hΓ (by positivity)
  have hB : d * u * q' / q ≤ 8 * T ^ 2 / β ^ 2 := by
    rcases eq_or_lt_of_le hq' with h | h
    · rw [← h, mul_zero, zero_div]
      positivity
    · have w190203 : 0 < q' * Γ := mul_pos h w782111
      calc d * u * q' / q ≤ d * u * q' / (q' * Γ) :=
            div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg w579870 hu0) hq') w190203 hq
        _ = d * u / Γ := by rw [mul_comm q' Γ, mul_div_mul_right _ _ h.ne']
        _ ≤ 8 * T ^ 2 / β ^ 2 := hdu
  have h32 : 32 * T ^ 2 ≤ β := by
    calc 32 * T ^ 2 ≤ T ^ 998 * T ^ 2 :=
          mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_self_pow₀ w902941 (by norm_num)))
            (sq_nonneg T)
      _ = T ^ 1000 := by ring
      _ ≤ β := w646218
  have c1 : 8 * T ^ 2 / β ^ 2 ≤ τ / 4 := by
    calc 8 * T ^ 2 / β ^ 2 ≤ 1 / (4 * β) := by
          rw [div_le_div_iff₀ (pow_pos w814361 2) (by linarith)]
          have := mul_le_mul_of_nonneg_right h32 w814361.le
          linarith
      _ = β⁻¹ / 4 := by ring
      _ ≤ τ / 4 := by linarith
  have w376869 : 8 * T ^ 2 * w465045 ^ 1000 ≤ T ^ 1000 := by
    have a : T ^ 34 = w465045 ^ 1000 * w465045 ^ 20 := by rw [hT]; ring
    have b : 8 ≤ w465045 ^ 20 := le_trans (by linarith) (le_self_pow₀ w857782 (by norm_num))
    have c : T ^ 34 ≤ T ^ 998 := pow_le_pow_right₀ w902941 (by norm_num)
    have k := mul_le_mul_of_nonneg_left b (pow_pos w267885 1000).le
    have w624631 : 8 * w465045 ^ 1000 ≤ T ^ 998 := by linarith
    calc 8 * T ^ 2 * w465045 ^ 1000 = T ^ 2 * (8 * w465045 ^ 1000) := by ring
      _ ≤ T ^ 2 * T ^ 998 := mul_le_mul_of_nonneg_left w624631 (sq_nonneg T)
      _ = T ^ 1000 := by ring
  have c2 : 8 * T ^ 2 / β ^ 2 ≤ (w465045 ^ 1000)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ (pow_pos w814361 2) (pow_pos w267885 1000)]
    have := le_self_pow₀ w195375 (show (2 : ℕ) ≠ 0 by norm_num)
    linarith
  exact ⟨le_trans hB c1, le_trans hB c2⟩

end w883580.Field.v690086.w993584.w207960
