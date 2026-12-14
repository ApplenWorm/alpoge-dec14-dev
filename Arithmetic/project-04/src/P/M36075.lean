import P.M24717

set_option autoImplicit false
namespace w258468.w872511
open MvPolynomial IntermediateField GT
def w133511 (B : ℕ) (k L : Type) [Field k] [Field L] [Algebra k L] : Prop := {W : IntermediateField k L | w909576 k W}.encard ≤ B ∧
  ∀ (W : Type) [Field W] [Algebra k W], w909576 k W → ENat.card (W →ₐ[k] L) ≤ B
def w915357 : Prop := ∀ (k L : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Algebra k L] (N δ : ℕ) (X : Set (Fin N → k)) (ξ : Fin N → L), w803620.v893965.v468098 δ X →
  (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → adjoin k (Set.range ξ) = ⊤ → w133511 (2 ^ (δ + 2) ^ 2 ^ (2 * N + 24)) k L
def w259511 : Prop := ∀ (k L : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Algebra k L] (n v : ℕ) (z : Fin n → L) (D : Fin n → Derivation k L L), w909576 k L →
  IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 → (∀ᶠ j : ℕ in Filter.atTop, Module.finrank k (Submodule.span k {g | v703907 D j g}) ≤ v * j ^ n) →
    w133511 (2 ^ (v + 2) ^ 2 ^ (4 * n + 44)) k L
end w258468.w872511
