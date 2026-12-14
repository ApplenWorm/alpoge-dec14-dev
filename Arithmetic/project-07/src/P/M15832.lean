module

public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import Mathlib.NumberTheory.ModularForms.Discriminant

@[expose] public section

open UpperHalfPlane

noncomputable section

namespace ModularForm

def w695924 (τ : ℍ) : ℂ := E₄ τ ^ 3 / discriminant τ

end ModularForm
