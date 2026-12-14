module

public import P.M00031
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

@[expose] public section

open scoped UpperHalfPlane MatrixGroups

namespace w114769

theorem w891620.mul {X Y : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ τ₃ : ℍ} (hX : w891620 X τ₂ τ₃)
    (hY : w891620 Y τ₁ τ₂) : w891620 (X * Y) τ₁ τ₃ := by
  refine ⟨by rw [Matrix.det_mul]; exact mul_pos hX.1 hY.1, ?_⟩
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  linear_combination ((X 0 0 : ℂ) - X 1 0 * τ₃) * hY.2 + ((Y 1 0 : ℂ) * τ₁ + Y 1 1) * hX.2

theorem w783083 (g : SL(2, ℤ)) (τ : ℍ) :
    w891620 (g : Matrix (Fin 2) (Fin 2) ℤ) τ (g • τ) := by
  refine ⟨by rw [Matrix.SpecialLinearGroup.det_coe]; exact one_pos, ?_⟩
  have hd : ((g 1 0 : ℂ) * τ + g 1 1) ≠ 0 := by
    have := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ g) τ
    simpa [UpperHalfPlane.denom] using this
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  field_simp
  rw [mul_comm (τ : ℂ), mul_div_cancel_right₀ _ hd]

end w114769
