import P.M91941

set_option autoImplicit false
namespace w258468
open IntermediateField GT

def v306242 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ n : ℕ, ∀ m ≥ G n, ∀ (k N : Type) [Field k] [CharZero k] [Field N] [Algebra k N] (K : IntermediateField k N) [IsGalois K N]
  (z : Fin n → N) (D : Fin n → Derivation k N N), w803620.v775441 k N → w909576 k N → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 → (∀ i, z i ∈ K) →
    adjoin k {a | ∃ g ∈ K, ∃ g' ∈ K, v703907 D m g ∧ v703907 D m g' ∧ a = g / g'} = K
def w208750 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (n : ℕ) (v : ℝ) (k N : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field N] [Algebra k N]
  (z : Fin n → N) (D : Fin n → Derivation k N N), w909576 k N → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 →
    (∀ᶠ j : ℕ in Filter.atTop, (Module.finrank k (Submodule.span k {g | v703907 D j g}) : ℝ) ≤ v * j ^ n) → Finite (N ≃ₐ[k] N) ∧ (Nat.card (N ≃ₐ[k] N) : ℝ) ≤ G n * v
end w258468
