module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

@[expose] public section

open UpperHalfPlane

noncomputable section

namespace w243448

def w579006 (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  m.divisorsAntidiagonal.biUnion fun ad ↦ (Finset.range ad.2).image fun b ↦ (ad.1, b, ad.2)

def w476284 (x : ℕ × ℕ × ℕ) (τ : ℍ) : ℍ :=
  ofComplex (((x.1 : ℂ) * τ + x.2.1) / x.2.2)

end w243448
