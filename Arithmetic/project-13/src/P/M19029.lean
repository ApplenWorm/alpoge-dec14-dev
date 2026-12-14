import P.M58000
import P.M17668
import P.M80816

section

noncomputable section
namespace w439130.V.w618655.Field
open w351061 NumberField Height MvPolynomial Module w439130.V.w972680
open w439130.w966260.Core (v827334)
open Fintype (card)

structure v686540 (g : ℕ) (X : v386368) {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K)
    (w : ι → X.K) : Prop where
  indep : AlgebraicIndependent ℚ y
  base : X.κ = gen c
  top : gen (Sum.elim c w) = ⊤
  card_le : card τ + card γ + card ι + X.s ≤ g
  size : (∀ j, w854558 g y (c j)) ∧ (∀ l, w854558 g y (w l)) ∧ ∀ i, w854558 g y (X.T i)

variable (G : ℕ → ℕ)

end w439130.V.w618655.Field
