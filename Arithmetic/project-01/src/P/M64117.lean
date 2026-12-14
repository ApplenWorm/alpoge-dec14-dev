import P.M36030

set_option autoImplicit false
namespace w258468
open MvPolynomial IntermediateField

def w838175 (p : ℕ → ℕ → ∀ (k L : Type) [Field k] [Field L] [Algebra k L], Prop) : Prop :=
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ (k L : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Algebra k L] (σ N : ℕ) (X : Set (Fin N → k)) (ξ : Fin N → L),
    N ≤ σ → w803620.v893965.v468098 σ X → (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → adjoin k (Set.range ξ) = ⊤ → p σ (G σ) k L
def w978068 : Prop := w838175 fun σ B k L _ _ _ => {W : IntermediateField k L | v752461 σ k W}.encard ≤ B
def v006515 : Prop := w838175 fun σ B k L _ _ _ => ∀ (W : Type) [Field W] [Algebra k W], v752461 σ k W → ENat.card (W →ₐ[k] L) ≤ B
end w258468
