import P.M24717

set_option autoImplicit false
namespace w258468.v819083
open MvPolynomial IntermediateField w848704 GT w803620.v893965 Set
def w096640 (p : ∀ {k : Type} [Field k] {N : ℕ}, ℕ → Set k → Set (Fin N → k) → Prop) : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ N : ℕ), N ≤ σ → ∀ t : Set k, AlgebraicIndepOn ℚ id t →
    ∀ K : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K ≤ σ → ∀ X : Set (Fin N → k), v468098 σ X → p (ack 23 (σ + 1)) (K : Set k) X
def v419420 : Prop := w096640 fun B K X => (∃ e, w685947 e X) → ∃ P, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧ ∀ x ∈ v566686 K X, eval x P = 0
def w805659 : Prop := w096640 fun B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ v566686 K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, w508020 X Z ∧ v468098 B Z ∧ ∀ e, ¬ w685947 e Z
def v028199 : Prop := w096640 fun {k _ N} B K X => (∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
  (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → w909576 k (adjoin k (range ξ))) → (v566686 K X).encard ≤ B
end w258468.v819083
