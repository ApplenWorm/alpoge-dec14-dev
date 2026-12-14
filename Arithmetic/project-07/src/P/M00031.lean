module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

open scoped UpperHalfPlane

namespace w114769

def w891620 (X : Matrix (Fin 2) (Fin 2) ℤ) (τ₁ τ₂ : ℍ) : Prop :=
  0 < X.det ∧ (X 0 0 : ℂ) * τ₁ + X 0 1 = (X 1 0 * τ₁ + X 1 1) * τ₂

def w109447 {p : ℕ} (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (X : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  X.map ((↑) : ℤ → ZMod p) ≠ 0 ∧ 0 < X.det ∧
    ((X.map ((↑) : ℤ → ZMod p) * ψ.adjugate).trace = 0 ∧ X.det ^ 2 ≤ p ∨
    (∃ k : ZMod p, X.map ((↑) : ℤ → ZMod p) = k • ψ) ∧ X.det ^ 2 ≤ p ^ 3)

end w114769
