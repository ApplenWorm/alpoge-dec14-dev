import Mathlib
import P.M33870
import P.M62015
import P.M67446
import P.M11272

namespace v648205
namespace w122608

open Complex

theorem w719055 (x h : ℝ) (hx : 2 ≤ x) (hh : 0 < h) (ρ : ℂ) (hρ : ρ.re = 1 / 2) :
    ‖Core.w262424 (x + h) ρ - Core.w262424 x ρ‖ ≤
      h * (√(x + h) * min (1 / ‖ρ‖) (2 * (x + h) / h / ‖ρ‖ ^ 2) + 4 / ‖ρ * (ρ + 1)‖) := by
  have w186312 : ρ ≠ 0 := by
    intro h0; rw [h0] at hρ; norm_num at hρ
  have w640889 : ρ ≠ -1 := by
    intro h0; rw [h0] at hρ; norm_num at hρ
  have w653026 : ρ + 1 ≠ 0 := by
    intro h0; exact w640889 (eq_neg_of_add_eq_zero_left h0)
  have hD : ρ * (ρ + 1) ≠ 0 := mul_ne_zero w186312 w653026
  have w373120 : 0 < ‖ρ‖ := norm_pos_iff.mpr w186312
  have w176714 : (ρ + 1).re = 3 / 2 := by simp [hρ]; norm_num
  have w841986 : ‖ρ‖ ≤ ‖ρ + 1‖ := by
    have h2 : ‖ρ‖ ^ 2 ≤ ‖ρ + 1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp [hρ]; norm_num
    nlinarith [norm_nonneg ρ, norm_nonneg (ρ + 1)]
  have w446003 : ‖ρ‖ ^ 2 ≤ ‖ρ * (ρ + 1)‖ := by
    rw [norm_mul, sq]; exact mul_le_mul_of_nonneg_left w841986 w373120.le
  have w828469 : 0 < ‖ρ * (ρ + 1)‖ := norm_pos_iff.mpr hD
  have hx0 : 0 < x := by linarith
  have hxh : 0 < x + h := by linarith
  set P : ℂ := ((x + h : ℝ) : ℂ) ^ (ρ + 1) - (x : ℂ) ^ (ρ + 1) with hP
  have hdiff : Core.w262424 (x + h) ρ - Core.w262424 x ρ =
      (h : ℂ) * (1 - (2 : ℂ) ^ (ρ + 1)) / (ρ * (ρ + 1)) + P / (ρ * (ρ + 1)) := by
    rw [Core.w815207 (x + h) (by linarith) ρ w186312 w640889, Core.w815207 x hx ρ w186312 w640889,
      ← sub_div, ← add_div, hP]
    congr 1
    push_cast
    ring
  have w839788 : ‖(2 : ℂ) ^ (ρ + 1)‖ ≤ 3 := by
    have : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
    rw [← this, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), w176714]
    have hnn : 0 ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
    have hsq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    nlinarith
  have hA : ‖(h : ℂ) * (1 - (2 : ℂ) ^ (ρ + 1)) / (ρ * (ρ + 1))‖ ≤ h * (4 / ‖ρ * (ρ + 1)‖) := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hh.le
    apply div_le_div_of_nonneg_right _ w828469.le
    calc ‖1 - (2 : ℂ) ^ (ρ + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖(2 : ℂ) ^ (ρ + 1)‖ := norm_sub_le _ _
      _ ≤ 1 + 3 := by rw [norm_one]; linarith
      _ = 4 := by norm_num
  have hsq : √(x + h) = (x + h) ^ (1 / (2 : ℝ)) := Real.sqrt_eq_rpow _
  have hB1 : ‖P / (ρ * (ρ + 1))‖ ≤ h * (√(x + h) * (1 / ‖ρ‖)) := by
    have hint : ∫ t in x..(x + h), (t : ℂ) ^ ρ = P / (ρ + 1) := by
      rw [integral_cpow (Or.inl (by rw [hρ]; norm_num)), hP]
    have hPe : P = (ρ + 1) * ∫ t in x..(x + h), (t : ℂ) ^ ρ := by
      rw [hint]; field_simp
    have hI : ‖∫ t in x..(x + h), (t : ℂ) ^ ρ‖ ≤ √(x + h) * |x + h - x| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [Set.uIoc_of_le (by linarith)] at ht
      have w846707 : 0 < t := by linarith [ht.1]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos w846707, hρ, hsq]
      exact Real.rpow_le_rpow w846707.le ht.2 (by norm_num)
    have habs : |x + h - x| = h := by rw [add_sub_cancel_left, abs_of_pos hh]
    rw [habs] at hI
    rw [hPe, mul_comm ρ, ← div_div, mul_div_cancel_left₀ _ w653026, norm_div]
    rw [mul_one_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ w373120.le
    linarith
  have w347809 : ‖P / (ρ * (ρ + 1))‖ ≤ h * (√(x + h) * (2 * (x + h) / h / ‖ρ‖ ^ 2)) := by
    have w462571 : (x + h) ^ ((3 : ℝ) / 2) = (x + h) * √(x + h) := by
      rw [hsq, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hxh, Real.rpow_one]
    have w773064 : ‖P‖ ≤ 2 * ((x + h) * √(x + h)) := by
      rw [hP]
      calc ‖((x + h : ℝ) : ℂ) ^ (ρ + 1) - (x : ℂ) ^ (ρ + 1)‖
          ≤ ‖((x + h : ℝ) : ℂ) ^ (ρ + 1)‖ + ‖(x : ℂ) ^ (ρ + 1)‖ := norm_sub_le _ _
        _ = (x + h) ^ ((3 : ℝ) / 2) + x ^ ((3 : ℝ) / 2) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hxh, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
            w176714]
        _ ≤ (x + h) ^ ((3 : ℝ) / 2) + (x + h) ^ ((3 : ℝ) / 2) := by
          gcongr
          linarith
        _ = 2 * ((x + h) * √(x + h)) := by rw [w462571]; ring
    have heq : h * (√(x + h) * (2 * (x + h) / h / ‖ρ‖ ^ 2)) =
        2 * ((x + h) * √(x + h)) / ‖ρ‖ ^ 2 := by
      field_simp
    rw [heq, norm_div]
    calc ‖P‖ / ‖ρ * (ρ + 1)‖ ≤ 2 * ((x + h) * √(x + h)) / ‖ρ * (ρ + 1)‖ :=
          div_le_div_of_nonneg_right w773064 w828469.le
      _ ≤ 2 * ((x + h) * √(x + h)) / ‖ρ‖ ^ 2 := by
          apply div_le_div_of_nonneg_left _ (by positivity) w446003
          positivity
  have hB : ‖P / (ρ * (ρ + 1))‖ ≤
      h * (√(x + h) * min (1 / ‖ρ‖) (2 * (x + h) / h / ‖ρ‖ ^ 2)) := by
    rw [mul_min_of_nonneg _ _ (Real.sqrt_nonneg _), mul_min_of_nonneg _ _ hh.le]
    exact le_min hB1 w347809
  rw [hdiff]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ h * (√(x + h) * min (1 / ‖ρ‖) (2 * (x + h) / h / ‖ρ‖ ^ 2)) +
        h * (4 / ‖ρ * (ρ + 1)‖) := by linarith
    _ = _ := by ring

end w122608
end v648205
