module
public import P.M92537

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w761928.w297494

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400

theorem w614048 {P M w716763 T h : ℝ} (w513829 : 2 ≤ w716763) (hT : 100 ≤ T) (hP0 : 0 ≤ P) (w551916 : P ≤ M)
    (hh : h ≤ P * ((1 / w716763) * Real.log (1 / (1 / w716763)) + 2 * (1 / w716763) +
      ((T ^ 8)⁻¹ * Real.log (1 / (T ^ 8)⁻¹) + 2 * (T ^ 8)⁻¹))) :
    2 * √h ≤ √M * (4 * √(10 * Real.log w716763 / w716763) + 4 / T) := by
  have w632629 : 0 < w716763 := by linarith
  have w404670 : 0 < T := by linarith
  have w946225 : Real.log 2 ≤ Real.log w716763 := Real.log_le_log (by norm_num) w513829
  have w667311 := Real.log_two_gt_d9
  have hx0 : 0 ≤ 10 * Real.log w716763 / w716763 := div_nonneg (by linarith) w632629.le
  have ha : (1 / w716763) * Real.log (1 / (1 / w716763)) + 2 * (1 / w716763) ≤ 10 * Real.log w716763 / w716763 := by
    rw [one_div_one_div]
    have e : (1 / w716763) * Real.log w716763 + 2 * (1 / w716763) = (Real.log w716763 + 2) / w716763 := by ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) w632629.le
  have hb : (T ^ 8)⁻¹ * Real.log (1 / (T ^ 8)⁻¹) + 2 * (T ^ 8)⁻¹ ≤ (1 / T) ^ 2 := by
    have w754594 : Real.log (1 / (T ^ 8)⁻¹) = 8 * Real.log T := by
      rw [one_div, inv_inv, Real.log_pow]; norm_num
    have w180663 : Real.log T ≤ T := (Real.log_le_sub_one_of_pos w404670).trans (by linarith)
    have h5 : (100 : ℝ) ≤ T ^ 5 := le_trans hT (le_self_pow₀ (by linarith) (by norm_num))
    have w911673 : 100 * T ≤ T ^ 6 := by
      have w727708 : T ^ 6 = T * T ^ 5 := by ring
      rw [w727708]; nlinarith
    have hs0 : 0 ≤ (T ^ 8)⁻¹ := by positivity
    have hy : (1 / T) ^ 2 = (T ^ 8)⁻¹ * T ^ 6 := by
      have hT' : T ≠ 0 := w404670.ne'
      field_simp
    rw [w754594, hy]
    have hk : 8 * Real.log T + 2 ≤ T ^ 6 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hk hs0]
  set x := √(10 * Real.log w716763 / w716763) with w099048
  have hxx : x ^ 2 = 10 * Real.log w716763 / w716763 := Real.sq_sqrt hx0
  have w961844 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ 1 / T := by positivity
  have w110892 : 0 ≤ x ^ 2 + (1 / T) ^ 2 := by positivity
  have w646646 : 0 ≤ M := hP0.trans w551916
  have hab : h ≤ M * (x ^ 2 + (1 / T) ^ 2) := by
    have hsum : (1 / w716763) * Real.log (1 / (1 / w716763)) + 2 * (1 / w716763) +
        ((T ^ 8)⁻¹ * Real.log (1 / (T ^ 8)⁻¹) + 2 * (T ^ 8)⁻¹) ≤ x ^ 2 + (1 / T) ^ 2 := by
      rw [hxx]; linarith
    calc h ≤ _ := hh
      _ ≤ P * (x ^ 2 + (1 / T) ^ 2) := mul_le_mul_of_nonneg_left hsum hP0
      _ ≤ M * (x ^ 2 + (1 / T) ^ 2) := mul_le_mul_of_nonneg_right w551916 w110892
  have hsq : √h ≤ √M * (x + 1 / T) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ x + 1 / T), ← Real.sqrt_mul w646646]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg w646646 (mul_nonneg w961844 hy0)]
  have w630804 : 0 ≤ √M := Real.sqrt_nonneg _
  have w033666 : 4 / T = 4 * (1 / T) := by ring
  rw [w033666]
  nlinarith [mul_nonneg w630804 w961844, mul_nonneg w630804 hy0]

end w920300.v307400.w761928.w297494
