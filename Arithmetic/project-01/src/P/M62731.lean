import P.M78943

noncomputable section

open MvPolynomial

namespace w341306.v690086

def w730643 : Prop := ∀ (n d : ℕ), 3 ≤ d → ∀ (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CharZero A]
  [Algebra.FiniteType ℤ A], ∃ T : Finset (MvPolynomial (Fin n) A), ∀ F : MvPolynomial (Fin n) A, F.IsHomogeneous d →
    w209013 F → ∃ F₀ ∈ T, ∃ g : GL (Fin n) A, F = subst g.val F₀

end w341306.v690086
