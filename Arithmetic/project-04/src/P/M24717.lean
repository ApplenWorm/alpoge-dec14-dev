import P.M91941

set_option autoImplicit false
noncomputable section
namespace w803620.v893965
open MvPolynomial IntermediateField w848704 GT

section
variable {k : Type} [Field k] {N : ℕ}
def v468098 (δ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ T : Set (MvPolynomial (Fin N) k), (∀ A ∈ T, A.totalDegree ≤ δ) ∧ X = {x | ∀ A ∈ T, eval x A = 0}
def w685947 (δ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : Fin N → L) (a : Fin δ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k)
    (W : IntermediateField k L), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ (∀ i, (a i).totalDegree ≤ δ) ∧ b.totalDegree ≤ δ ∧
    W = adjoin k (Set.range fun i => aeval ξ (a i) / aeval ξ b) ∧ W ≠ ⊥ ∧ w909576 k W
def v566686 (K : Set k) (X : Set (Fin N → k)) : Set (Fin N → k) := {x ∈ X | ∀ i, x i ∈ K}
end
def w096640 (p : ∀ {k : Type} [Field k] {N : ℕ}, ℕ → ℕ → Set k → Set (Fin N → k) → Prop) : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N δ d : ℕ), ∃ B, ∀ t : Set k, AlgebraicIndepOn ℚ id t →
    ∀ K : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K ≤ d → ∀ X : Set (Fin N → k), v468098 δ X → p δ B (K : Set k) X

def v419420 : Prop := w096640 fun δ B K X => w685947 δ X →
  ∃ P, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧ ∀ x ∈ v566686 K X, eval x P = 0
def v748001 : Prop := ∀ μ : ℕ → ℕ, w096640 fun _ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ v566686 K X ⊆ ⋃₀ 𝒵 ∧
  ∀ Z ∈ 𝒵, w508020 X Z ∧ ∃ e ≤ B, v468098 e Z ∧ ¬ w685947 (μ e) Z
def v028199 : Prop := w096640 fun {k _ N} _ B K X => (∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
  (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → w909576 k (adjoin k (Set.range ξ))) → (v566686 K X).encard ≤ B
def v310521 : Prop := ∀ (ι ν : Type) [Fintype ι] [Fintype ν] (T : Set (MvPolynomial (ι ⊕ ν) ℚ)) (𝔭 : Ideal (MvPolynomial ι ℚ)), 𝔭.IsPrime →
  ∃ s ∉ 𝔭, ∃ g : Prop, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (c : ι → k), (∀ P ∈ 𝔭, aeval c P = 0) → aeval c s ≠ 0 →
    ∀ (L : Type) [Field L] [Algebra k L] (ξ : ν → L), (∀ P : MvPolynomial ν k, aeval ξ P = 0 ↔ ∀ x, (∀ A ∈ T, aeval (Sum.elim c x) A = 0) → eval x P = 0) →
      (w909576 k (adjoin k (Set.range ξ)) ↔ g)

def v690086 : Prop := v419420 ∧ v748001 ∧ v028199

end w803620.v893965
