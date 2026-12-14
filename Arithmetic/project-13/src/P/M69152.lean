import P.M66040

section

open scoped BigOperators
noncomputable section
namespace w439130.w000119
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w439130.v896959

def w193011 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) : Polynomial R :=
  aeval ![1, Polynomial.X] G

def w756441 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (q : ℕ) (G : MvPolynomial (Fin 2)
      (WittVector p (w080701.w702044 p))), 1 ≤ q →
    G.IsHomogeneous q → IsUnit (w009707 G 0 1) →
    ∀ (w965044 : WittVector p (w080701.w702044 p)) (u w : Polynomial (WittVector p (w080701.w702044 p))),
        IsUnit w965044 →
      u * w193011 G + w * Polynomial.derivative (w193011 G) = Polynomial.C w965044 →
      ∃ θ : Fin q → WittVector p (w080701.w702044 p), Function.Injective (fun v => (θ v).coeff 0) ∧
        G = C (w009707 G 0 1) * ∏ v, (X 1 - C (θ v) * X 0)

end w439130.w000119
