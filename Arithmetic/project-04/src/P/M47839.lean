module

public import P.M75613
public import P.M15832
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

noncomputable section

namespace w243448

def w875505 (m : ℕ) (τ : ℍ) : ℂ[X] :=
  ∏ x ∈ w579006 m, (X - C (w695924 (w476284 x τ)))

end w243448
