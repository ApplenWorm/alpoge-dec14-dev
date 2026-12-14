import P.M24717

set_option autoImplicit false
noncomputable section
namespace w258468
open MvPolynomial IntermediateField w848704 GT
open w803620.v893965 (v468098 v566686)

def v752461 (σ : ℕ) (k K : Type) [Field k] [Field K] [Algebra k K] : Prop :=
  ∃ (n : ℕ) (z : Fin n → K) (D : Fin n → Derivation k K K) (m : ℕ) (g : K), IsTranscendenceBasis k z ∧
    (Matrix.of fun i j => D i (z j)) = 1 ∧ 0 < m ∧ m ≤ σ ∧ g ≠ 0 ∧ v703907 D m g ∧ ∀ i, v703907 D m (g * z i)
section
variable {k : Type} [Field k] {N : ℕ}
def w685947 (σ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : Fin N → L) (a : Fin σ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k)
    (W : IntermediateField k L), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ (∀ i, (a i).totalDegree ≤ σ) ∧ b.totalDegree ≤ σ ∧
    W = adjoin k (Set.range fun i => aeval ξ (a i) / aeval ξ b) ∧ W ≠ ⊥ ∧ v752461 σ k W
def v820467 (B : ℕ) (K : Set k) (X : Set (Fin N → k)) : Prop :=
  ∃ P, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧ ∀ x ∈ v566686 K X, eval x P = 0
end
def w096640 (p : ∀ {k : Type} [Field k] {N : ℕ}, ℕ → ℕ → Set k → Set (Fin N → k) → Prop) : Prop :=
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ N : ℕ), N ≤ σ → ∀ t : Set k, AlgebraicIndepOn ℚ id t →
    ∀ K : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K ≤ σ → ∀ X : Set (Fin N → k), v468098 σ X → p σ (G σ) (K : Set k) X

def v419420 : Prop := w096640 fun σ B K X => w685947 σ X → v820467 B K X
def v374654 : Prop := w096640 fun {k _ N} _ B K X => ∀ (F : MvPolynomial (Fin N) k) (δ : ℕ), 3 ≤ N → N < δ → F.IsHomogeneous δ →
  (∀ x, (∀ i, eval x (pderiv i F) = 0) → x = 0) → X = {x | eval x F = 0} → v820467 B K X
def v748001 : Prop := ∀ μ : ℕ → ℕ, Computable μ → w096640 fun _ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ v566686 K X ⊆ ⋃₀ 𝒵 ∧
  ∀ Z ∈ 𝒵, w508020 X Z ∧ ∃ e ≤ B, v468098 e Z ∧ ¬ w685947 (μ e) Z
def v028199 : Prop := w096640 fun {k _ N} σ B K X => (∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
  (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → v752461 σ k (adjoin k (Set.range ξ))) → (v566686 K X).encard ≤ B

def v690086 : Prop := v419420 ∧ v374654 ∧ v748001 ∧ v028199
end w258468
