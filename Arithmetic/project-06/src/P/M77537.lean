import P.M57941

namespace w439130.w906888
open NumberField Module

theorem w989390 (F : Type) [Field F] [NumberField F] :
    (finrank ℚ F : ℝ) ≤ 2 * (1 + Real.log |(discr F : ℝ)|) := by
  set d := finrank ℚ F
  have hD1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have h := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast h
  have w823810 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD1
  rcases Nat.lt_or_ge 1 d with hd | hd
  · have hM : (4 / 9 : ℝ) * (3 * Real.pi / 4) ^ d ≤ |(discr F : ℝ)| := by
      have h := abs_discr_ge hd
      rwa [Int.cast_abs] at h
    have hpos : 0 < (4 / 9 : ℝ) * (3 * Real.pi / 4) ^ d := by positivity
    have hl := Real.log_le_log hpos hM
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hl
    have h1 : -1 ≤ Real.log (4 / 9 : ℝ) := by
      have e1 : Real.log (4 / 9 : ℝ) = 2 * Real.log (2 / 3) := by
        rw [show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num, Real.log_pow]
        norm_num
      have e2 : Real.log (2 / 3 : ℝ) = -Real.log (3 / 2) := by
        rw [← Real.log_inv]
        norm_num
      have h32 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
      linarith
    have h2 : 1 / 2 ≤ Real.log (3 * Real.pi / 4) := by
      have hx : 0 < 4 / (3 * Real.pi) := by positivity
      have hle := Real.log_le_sub_one_of_pos hx
      have e : Real.log (4 / (3 * Real.pi)) = -Real.log (3 * Real.pi / 4) := by
        rw [← Real.log_inv, inv_div]
      have w740289 : 4 / (3 * Real.pi) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [Real.pi_gt_three]
      linarith
    have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have hmul : (d : ℝ) * (1 / 2) ≤ d * Real.log (3 * Real.pi / 4) :=
      mul_le_mul_of_nonneg_left h2 w579870
    linarith
  · have h : (d : ℝ) ≤ 1 := by exact_mod_cast hd
    linarith

end w439130.w906888
