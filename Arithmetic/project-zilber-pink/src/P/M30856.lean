import Mathlib
import P.M33870
import P.M62015
import P.M67446
import P.M11272

namespace v648205
namespace w122608

open Complex

theorem w930460 (x y : ℝ) (hx : 2 ≤ x) (hxy : x ≤ y) :
    Core.w262424 y 1 - Core.w262424 x 1 = (((y - x) * (x + y - 3) / 2 : ℝ) : ℂ) := by
  have hy : 2 ≤ y := le_trans hx hxy
  rw [Core.w471146 y hy, Core.w471146 x hx, ← Complex.ofReal_sub]
  congr 1
  ring

theorem w142462 (x y : ℝ) (hx : 2 ≤ x) (hxy : x ≤ y) :
    ‖Core.w262424 y 0 - Core.w262424 x 0‖ ≤ (y - x) * (Real.log y + 1) := by
  have hy : 2 ≤ y := le_trans hx hxy
  rw [Core.w620868 y hy, Core.w620868 x hx, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have h1 : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  have h2 : Real.log (x / y) ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
  rw [Real.log_div hy0.ne' hx0.ne'] at h1
  rw [Real.log_div hx0.ne' hy0.ne'] at h2
  have w860464 : x * (Real.log y - Real.log x) ≤ y - x := by
    calc x * (Real.log y - Real.log x) ≤ x * (y / x - 1) := mul_le_mul_of_nonneg_left h1 hx0.le
      _ = y - x := by field_simp
  have h2' : y * (Real.log x - Real.log y) ≤ x - y := by
    calc y * (Real.log x - Real.log y) ≤ y * (x / y - 1) := mul_le_mul_of_nonneg_left h2 hy0.le
      _ = x - y := by field_simp
  have w667311 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have w437485 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have w308160 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hd : 0 ≤ y - x := sub_nonneg.2 hxy
  have m1 : 0 ≤ (y - x) * Real.log 2 := mul_nonneg hd w308160
  have w066881 : 0 ≤ (y - x) * (Real.log x + 1 - 2 * Real.log 2) := mul_nonneg hd (by linarith)
  rw [abs_of_nonneg]
  · nlinarith
  · nlinarith

end w122608
end v648205
