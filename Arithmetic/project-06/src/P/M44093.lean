module

public import Mathlib.NumberTheory.Modular

@[expose] public section

open UpperHalfPlane

open scoped MatrixGroups

noncomputable section

namespace w243448

def w884590 (τ : ℍ) : ℝ := ⨆ γ : SL(2, ℤ), (γ • τ).im

end w243448
