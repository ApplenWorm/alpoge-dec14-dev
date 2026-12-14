module
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.NumberTheory.ModularForms.SlashActions

@[expose] public section

open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

noncomputable section

namespace UpperHalfPlane

def w226853 (z : ℍ) (w : ℂ) : ℂ :=
  (z.re : ℂ) + (z.im : ℂ) * (Complex.I * (1 + w) / (1 - w))

def w556623 (k : ℝ) (F : ℍ → ℂ) (ζ : ℍ) : ℝ :=
  ‖F ζ‖ * ζ.im ^ k

def w409926 : ℍ :=
  ⟨3 / 2 * Complex.I, by simp⟩

def w494153 (k T : ℝ) (M n : ℕ) : ℝ :=
  100 * Real.exp 4 * k * T ^ 2 * (2 * Real.log T + 5) / (M * n)

end UpperHalfPlane

