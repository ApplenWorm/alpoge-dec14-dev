module
public import P.M70680
public import P.M52888

public section

namespace w387988.w623502

open NumberField Height Module w351061

variable {F : Type} [Field F] [NumberField F]


theorem w852673 (τ : F ≃ₐ[ℚ] F) (x : F) : ht (τ x) = ht x := w552640 F τ x

theorem w643461 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos

theorem w552000 (x : F) : 0 ≤ ht x := div_nonneg (zero_le_logHeight₁ x) w643461.le

theorem w212495 (x : F) : ht x⁻¹ = ht x := by simp only [ht, logHeight₁_inv]

theorem w120988 (x : F) : ht (-x) = ht x := by simp only [ht, logHeight₁_neg]

theorem w658758 : ht (1 : F) = 0 := by simp [ht]

theorem w748277 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  exact div_le_div_of_nonneg_right (logHeight₁_mul_le x y) w643461.le

theorem w879351 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv, ← w212495 y]
  exact w748277 x y⁻¹

theorem w080101 (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have h := logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at h
  have hd := w643461 (F := F)
  rw [ht, ht, ht, ← add_div, div_add' _ _ _ hd.ne']
  exact div_le_div_of_nonneg_right (by linarith) hd.le

theorem w727055 (x y : F) : ht (x - y) ≤ ht x + ht y + Real.log 2 := by
  rw [sub_eq_add_neg, ← w120988 y]
  exact w080101 x (-y)

theorem w048554 (x : F) : mulHeight₁ x = Real.exp (finrank ℚ F * ht x) := by
  rw [ht, mul_div_cancel₀ _ w643461.ne', logHeight₁_eq_log_mulHeight₁,
    Real.exp_log (mulHeight₁_pos x)]

end w387988.w623502
