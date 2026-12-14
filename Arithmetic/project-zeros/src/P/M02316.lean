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

namespace w920300.Base.v476997.w061673

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w648824 w920300.v599355 w920300.Filter

theorem w138252 {sc : w816080} (hT : w841544 sc) {M Λ : ℝ} (w646646 : 0 ≤ M) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ))
    (w437587 : 0 ≤ Λ) (hΛ : Λ ≤ sc.T ^ (1 / 100 : ℝ)) :
    Λ * w001460 ((sc.T ^ 9)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) + v670591 sc 3 + 2 * (v670591 sc 2 * Real.sqrt M) ≤ v670591 sc 9 := by
  obtain ⟨w789912, -, -⟩ := hT
  have e2 : v670591 sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by rw [w920300.w648824.v670591]; norm_num
  have w694113 : v670591 sc 3 = sc.T ^ (-(1 / 27 : ℝ)) := by rw [w920300.w648824.v670591]; norm_num
  have w089285 : v670591 sc 9 = sc.T ^ (-((1 / 3 : ℝ) ^ 9)) := rfl
  rw [e2, w694113, w089285]
  generalize w954161 : sc.T = T at hM hΛ w789912 ⊢
  have w306891 : (16 : ℝ) ≤ T :=
    le_trans (le_trans (by norm_num : (16 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) w789912
  have w857782 : (1 : ℝ) ≤ T := le_trans (by norm_num) w306891
  have w404670 : (0 : ℝ) < T := lt_of_lt_of_le (by norm_num) w306891
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = T ^ (-(1 / 27 : ℝ)) := ⟨_, rfl⟩
  rw [← hu]
  have h5 : (5 : ℝ) ≤ T ^ (1 / 54 : ℝ) := by
    have hp : (5 : ℝ) ^ 54 ≤ T :=
      calc (5 : ℝ) ^ 54 ≤ 10 ^ 54 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ ≤ T := w789912
    have w574061 : (5 : ℝ) = ((5 : ℝ) ^ 54) ^ (1 / 54 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    calc (5 : ℝ) = ((5 : ℝ) ^ 54) ^ (1 / 54 : ℝ) := w574061
      _ ≤ T ^ (1 / 54 : ℝ) := Real.rpow_le_rpow (by positivity) hp (by norm_num)
  have h4 : 5 * u ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) := by
    have hs : u = T ^ (-(1 / 54 : ℝ)) * T ^ (-(1 / 54 : ℝ)) := by
      rw [hu, ← Real.rpow_add w404670]; norm_num
    have hpos : 0 < T ^ (1 / 54 : ℝ) := Real.rpow_pos_of_pos w404670 _
    have hs1 : 5 * T ^ (-(1 / 54 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg w404670.le, ← div_eq_mul_inv, div_le_one hpos]; exact h5
    have w344415 : T ^ (-(1 / 54 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) :=
      Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    have hnn : 0 ≤ T ^ (-(1 / 54 : ℝ)) := Real.rpow_nonneg w404670.le _
    calc 5 * u = (5 * T ^ (-(1 / 54 : ℝ))) * T ^ (-(1 / 54 : ℝ)) := by rw [hs]; ring
      _ ≤ 1 * T ^ (-(1 / 54 : ℝ)) := mul_le_mul_of_nonneg_right hs1 hnn
      _ ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) := by rw [one_mul]; exact w344415
  have hsq : Real.sqrt M ≤ T ^ (1 / 2000 : ℝ) := by
    calc Real.sqrt M ≤ Real.sqrt (T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hM
      _ = T ^ (1 / 2000 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul w404670.le]; norm_num
  have w238992 : 2 * (T ^ (-(1 / 9 : ℝ)) * Real.sqrt M) ≤ 2 * u := by
    have w354342 : T ^ (-(1 / 9 : ℝ)) * T ^ (1 / 2000 : ℝ) ≤ u := by
      rw [hu, ← Real.rpow_add w404670]
      exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    have := mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg w404670.le (-(1 / 9 : ℝ)))
    linarith
  have w910656 : T ^ (1 / 1000 : ℝ) ≤ T := by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = T := Real.rpow_one T
  have w551961 : 0 ≤ (T ^ 9)⁻¹ := by positivity
  have hτ : (T ^ 9)⁻¹ ≤ (T ^ 3)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by norm_num))
  have w822509 : ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) ≤ (T ^ 2)⁻¹ := by
    calc ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) ≤ ((T ^ 3)⁻¹) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow w551961 hτ (by norm_num)
      _ = T ^ ((-3 : ℝ) * (3 / 4)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_neg w404670.le, ← Real.rpow_mul w404670.le]; norm_num
      _ ≤ T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = (T ^ 2)⁻¹ := by rw [Real.rpow_neg w404670.le]; norm_cast
  have hκ : w001460 ((T ^ 9)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ 2 / T := by
    have w660186 : 3 * ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) + (T ^ 9)⁻¹ * T ^ (1 / 1000 : ℝ) ≤ (2 / T) ^ 2 := by
      have h2 : (T ^ 9)⁻¹ * T ^ (1 / 1000 : ℝ) ≤ (T ^ 3)⁻¹ * T :=
        mul_le_mul hτ w910656 (Real.rpow_nonneg w404670.le _) (by positivity)
      have e1 : (T ^ 3)⁻¹ * T = (T ^ 2)⁻¹ := by
        rw [show T ^ 3 = T ^ 2 * T by ring, mul_inv, mul_assoc, inv_mul_cancel₀ w404670.ne', mul_one]
      have w376330 : (2 / T) ^ 2 = 4 * (T ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]; norm_num
      rw [w376330]; linarith
    rw [w883580.w001460, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / T)]
    exact Real.sqrt_le_sqrt w660186
  have w371495 : Λ * w001460 ((T ^ 9)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ 2 * u := by
    have w336326 : 0 ≤ w001460 ((T ^ 9)⁻¹) (T ^ (1 / 1000 : ℝ)) := by
      rw [w883580.w001460]; exact Real.sqrt_nonneg _
    have w354342 : T ^ (1 / 100 : ℝ) * T⁻¹ ≤ u := by
      rw [hu, ← Real.rpow_neg_one, ← Real.rpow_add w404670]
      exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    calc Λ * w001460 ((T ^ 9)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ T ^ (1 / 100 : ℝ) * (2 / T) :=
          mul_le_mul hΛ hκ w336326 (Real.rpow_nonneg w404670.le _)
      _ = 2 * (T ^ (1 / 100 : ℝ) * T⁻¹) := by ring
      _ ≤ 2 * u := by linarith
  linarith

end w920300.Base.v476997.w061673
