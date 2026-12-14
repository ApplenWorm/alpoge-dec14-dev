module

public import P.M91130
public import P.M09247
public import P.M34069
public import P.M43701
public import P.M23067
public import P.M00916
public import P.M11926
public import P.M05341
public import P.M10658
public import P.M34013


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base.v476997.w887342

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w648824 w920300.v599355 w920300.Filter

theorem w809792 {sc : w816080} (hT : w841544 sc) {M Λ : ℝ} (w646646 : 0 ≤ M) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ))
    (w437587 : 0 ≤ Λ) (hΛ : Λ ≤ sc.T ^ (1 / 100 : ℝ)) :
    w729643 sc / 2 * Real.sqrt M + Λ * w001460 (M * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ v670591 sc 9 := by
  obtain ⟨w789912, -, -⟩ := hT
  generalize w954161 : sc.T = T at hM hΛ w789912 ⊢
  have w306891 : (16 : ℝ) ≤ T :=
    le_trans (le_trans (by norm_num : (16 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) w789912
  have w857782 : (1 : ℝ) ≤ T := le_trans (by norm_num) w306891
  have w404670 : (0 : ℝ) < T := lt_of_lt_of_le (by norm_num) w306891
  have hsq : Real.sqrt M ≤ T ^ (1 / 2000 : ℝ) := by
    calc Real.sqrt M ≤ Real.sqrt (T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hM
      _ = T ^ (1 / 2000 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul w404670.le]; norm_num
  have hc : w729643 sc = T ^ (-(1 / 27 : ℝ)) := by
    rw [w729643, v670591, w954161]; norm_num
  have w683786 : v670591 sc 9 = (T ^ ((1 / 3 : ℝ) ^ 9))⁻¹ := by
    rw [v670591, w954161, Real.rpow_neg w404670.le]
  rw [w683786]
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = T ^ ((1 / 3 : ℝ) ^ 9) := ⟨_, rfl⟩
  rw [← hb]
  have w055743 : 0 < b := hb ▸ Real.rpow_pos_of_pos w404670 _
  have w038255 : w729643 sc / 2 * Real.sqrt M ≤ b⁻¹ / 2 := by
    rw [hc]
    have w354342 : T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 2000 : ℝ) ≤ b⁻¹ := by
      rw [← Real.rpow_add w404670, hb, ← Real.rpow_neg w404670.le]
      exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    calc T ^ (-(1 / 27 : ℝ)) / 2 * Real.sqrt M ≤ T ^ (-(1 / 27 : ℝ)) / 2 * T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 2000 : ℝ)) / 2 := by ring
      _ ≤ b⁻¹ / 2 := by linarith
  have w551961 : 0 ≤ M * (T ^ 4)⁻¹ := by positivity
  have w910656 : T ^ (1 / 1000 : ℝ) ≤ T := by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = T := Real.rpow_one T
  have hτ : M * (T ^ 4)⁻¹ ≤ (T ^ 3)⁻¹ := by
    calc M * (T ^ 4)⁻¹ ≤ T * (T ^ 4)⁻¹ := mul_le_mul_of_nonneg_right (hM.trans w910656) (by positivity)
      _ = (T ^ 3)⁻¹ := by
        rw [show T ^ 4 = T * T ^ 3 by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ w404670.ne', one_mul]
  have w822509 : (M * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ (T ^ 2)⁻¹ := by
    calc (M * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ ((T ^ 3)⁻¹) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow w551961 hτ (by norm_num)
      _ = T ^ ((-3 : ℝ) * (3 / 4)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_neg w404670.le, ← Real.rpow_mul w404670.le]; norm_num
      _ ≤ T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = (T ^ 2)⁻¹ := by rw [Real.rpow_neg w404670.le]; norm_cast
  have hκ : w001460 (M * (T ^ 4)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ 2 / T := by
    have w660186 : 3 * (M * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) + M * (T ^ 4)⁻¹ * T ^ (1 / 1000 : ℝ) ≤ (2 / T) ^ 2 := by
      have h2 : M * (T ^ 4)⁻¹ * T ^ (1 / 1000 : ℝ) ≤ (T ^ 3)⁻¹ * T :=
        mul_le_mul hτ w910656 (Real.rpow_nonneg w404670.le _) (by positivity)
      have e1 : (T ^ 3)⁻¹ * T = (T ^ 2)⁻¹ := by
        rw [show T ^ 3 = T ^ 2 * T by ring, mul_inv, mul_assoc, inv_mul_cancel₀ w404670.ne', mul_one]
      have e2 : (2 / T) ^ 2 = 4 * (T ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]; norm_num
      rw [e2]; linarith
    rw [w883580.w001460, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / T)]
    exact Real.sqrt_le_sqrt w660186
  have w371495 : Λ * w001460 (M * (T ^ 4)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ b⁻¹ / 2 := by
    have hab : T ^ (1 / 100 : ℝ) * b ≤ T ^ (1 / 2 : ℝ) := by
      rw [hb, ← Real.rpow_add w404670]
      exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    have hcc : T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) = T := by rw [← Real.rpow_add w404670]; norm_num
    have w718466 : 4 ≤ T ^ (1 / 2 : ℝ) := by
      have w033666 : (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [w033666]; exact Real.rpow_le_rpow (by norm_num) w306891 (by norm_num)
    have key : 4 * (T ^ (1 / 100 : ℝ) * b) ≤ T := by
      calc 4 * (T ^ (1 / 100 : ℝ) * b) ≤ 4 * T ^ (1 / 2 : ℝ) := by linarith
        _ ≤ T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right w718466 (Real.rpow_nonneg w404670.le _)
        _ = T := hcc
    have w336326 : 0 ≤ w001460 (M * (T ^ 4)⁻¹) (T ^ (1 / 1000 : ℝ)) := by rw [w883580.w001460]; exact Real.sqrt_nonneg _
    have hb' : b ≠ 0 := w055743.ne'
    have hT' : T ≠ 0 := w404670.ne'
    calc Λ * w001460 (M * (T ^ 4)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ T ^ (1 / 100 : ℝ) * (2 / T) :=
          mul_le_mul hΛ hκ w336326 (Real.rpow_nonneg w404670.le _)
      _ = (4 * (T ^ (1 / 100 : ℝ) * b) / T) * (b⁻¹ / 2) := by field_simp; ring
      _ ≤ 1 * (b⁻¹ / 2) := mul_le_mul_of_nonneg_right ((div_le_one w404670).2 key) (by positivity)
      _ = b⁻¹ / 2 := one_mul _
  linarith

end w920300.Base.v476997.w887342
