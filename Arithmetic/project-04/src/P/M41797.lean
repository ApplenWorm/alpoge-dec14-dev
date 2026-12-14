import P.M36030

set_option autoImplicit false
noncomputable section
namespace w258468
open MvPolynomial IntermediateField w848704 GT
open w803620.v893965 (v468098 v566686)

def w446596 {k : Type} [Field k] {N : ℕ} (σ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : Fin N → L) (W : IntermediateField k L),
    (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ W ≤ adjoin k (Set.range ξ) ∧ W ≠ ⊥ ∧ v752461 σ k W
def v406858 : Prop := w096640 fun σ B K X => w446596 σ X → v820467 B K X
def v083320 : Prop := w096640 fun σ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ v566686 K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, w508020 X Z ∧ v468098 B Z ∧ ¬ w446596 σ Z
def w057328 : Prop := ∀ n : ℕ, ∃ σ, ∀ (k K : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K], Algebra.trdeg k K ≤ n → w909576 k K → v752461 σ k K
def v341710 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ σ, ∀ n ∈ Set.Icc 1 σ, ∀ m ∈ Set.Icc 1 σ, ∀ (K R : Type) [Field K] [NumberField K] [Field R] [Algebra K R]
  (z : Fin n → R) (D : Fin n → Derivation K R R) (r : ℕ) (ψ : Fin r → R), Module.finrank ℚ K ≤ σ → w803620.v775441 K R →
  IsTranscendenceBasis K z → (Matrix.of fun i j => D i (z j)) = 1 →
  (∀ᶠ j : ℕ in Filter.atTop, Module.rank K (Submodule.span K {g | v703907 D j g}) ≤ σ * j ^ n) →
  Submodule.span K (Set.range ψ) = {g | v703907 D m g} → adjoin K {a | ∃ i j, a = ψ i / ψ j} = ⊤ →
    ∃ B ≤ G σ, ∃ P : MvPolynomial (Fin r) K, P.IsHomogeneous B ∧ aeval ψ P ≠ 0 ∧
      ∀ x, (∀ (e : ℕ) (Q : MvPolynomial (Fin r) K), Q.IsHomogeneous e → aeval ψ Q = 0 → eval x Q = 0) → eval x P = 0

def w579039 : Prop := v406858 ∧ v083320 ∧ w057328 ∧ v341710
end w258468
