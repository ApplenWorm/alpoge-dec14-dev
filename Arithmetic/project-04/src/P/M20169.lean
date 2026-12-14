module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

open scoped MatrixGroups

namespace w114769

theorem w026613 (g : SL(2, ℤ)) :
    ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * (g : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]

theorem w459677 (g₁ g₂ : SL(2, ℤ)) {A M Y : Matrix (Fin 2) (Fin 2) ℤ}
    (h : Y * ((g₁ : Matrix (Fin 2) (Fin 2) ℤ) * A *
        ((g₁⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) =
      (g₂ : Matrix (Fin 2) (Fin 2) ℤ) * M * ((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * Y) :
    ((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * Y * (g₁ : Matrix (Fin 2) (Fin 2) ℤ) * A =
      M * (((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * Y *
        (g₁ : Matrix (Fin 2) (Fin 2) ℤ)) := by
  have h₁ := w026613 g₁
  have h₂ := w026613 g₂
  calc _ = ((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
        (Y * ((g₁ : Matrix (Fin 2) (Fin 2) ℤ) * A *
          ((g₁⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))) * (g₁ : Matrix (Fin 2) (Fin 2) ℤ) := by
        simp only [Matrix.mul_assoc, h₁, Matrix.mul_one]
    _ = _ := by
        rw [h]
        simp only [← Matrix.mul_assoc, h₂, Matrix.one_mul]

theorem w020285 (g : SL(2, ℤ)) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    ((g : Matrix (Fin 2) (Fin 2) ℤ) * M * ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)).adjugate =
      (g : Matrix (Fin 2) (Fin 2) ℤ) * M.adjugate *
        ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
  have hg : ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).adjugate = g := by
    rw [← Matrix.SpecialLinearGroup.coe_inv, inv_inv]
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hg,
    ← Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_assoc]

theorem w728259 {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) : A.adjugate = A.trace • (1 : Matrix (Fin 2) (Fin 2) R) - A := by
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.trace_fin_two]

theorem w854953 {R : Type*} [CommRing R]
    (N : Matrix (Fin 2) (Fin 2) R) :
    (2 • N - N.trace • (1 : Matrix (Fin 2) (Fin 2) R)).det = 4 * N.det - N.trace ^ 2 := by
  rw [two_nsmul]
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

end w114769
