import P.M23309

section

open scoped BigOperators
noncomputable section
namespace w439130
open w357961 w357961.w560388.w846893 MvPolynomial NumberField

def w475112 {R σ : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ m ∈ P.support, monomial m (P.coeff m * Δ ^ (e - m.sum fun _ t => t))

end w439130
