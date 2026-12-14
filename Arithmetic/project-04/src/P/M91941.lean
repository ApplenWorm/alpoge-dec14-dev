import P.M44114

set_option autoImplicit false
noncomputable section
namespace w803620
open MvPolynomial IntermediateField w848704 GT

def w988133 (p : ∀ (k Ω R : Type) [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R], Prop) : Prop :=
  ∀ (k Ω R : Type) [Field k] [CharZero k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R], p k Ω R
def v775441 (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] : Prop := ∀ a : R, IsAlgebraic Ω a → a ∈ (⊥ : IntermediateField Ω R)
def v499093 {Ω R L I : Type} [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Fintype I] (ι : I → R →ₐ[Ω] L) : Prop :=
  ⨆ i, (ι i).fieldRange = ⊤ ∧ Algebra.trdeg Ω L = Fintype.card I * Algebra.trdeg Ω R

def w664009 : Prop := w988133 fun k Ω R _ _ _ _ _ _ => v775441 Ω R → w909576 Ω R →
  ∃ n₀, ∀ n ≥ n₀, ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] (ι : Fin n → R →ₐ[Ω] L), v499093 ι →
    ∃ W : IntermediateField k L, w909576 k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L
def w444992 : Prop := w988133 fun k Ω R _ _ _ _ _ _ => w909576 k Ω → w909576 Ω R → w909576 k R
def v850837 : Prop := w988133 fun k Ω R _ _ _ _ _ _ => (⊤ : IntermediateField k R).FG → Algebra.trdeg k Ω = 1 →
  ∀ (O : ValuationSubring R) (S : Type) [Field S] [Algebra k S] (φ : O →+* S), Function.Surjective φ → IsLocalHom φ →
    (∀ c : k, ∃ h, φ ⟨algebraMap k R c, h⟩ = algebraMap k S c) → (∃ t : Ω, algebraMap Ω R t ∉ O) →
    Algebra.trdeg k S = Algebra.trdeg Ω R → w909576 k S → w909576 Ω R

section
variable {N : ℕ}
def v468098 (δ : ℕ) (X : Set (Fin N → w687479)) : Prop :=
  ∃ T : Set (MvPolynomial (Fin N) w687479), (∀ A ∈ T, A.totalDegree ≤ δ) ∧ X = {x | ∀ A ∈ T, eval x A = 0}
def w685947 (δ : ℕ) (X : Set (Fin N → w687479)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra w687479 L) (ξ : Fin N → L) (a : Fin δ → MvPolynomial (Fin N) w687479) (b : MvPolynomial (Fin N) w687479)
    (W : IntermediateField w687479 L), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ (∀ i, (a i).totalDegree ≤ δ) ∧ b.totalDegree ≤ δ ∧
    W = adjoin w687479 (Set.range fun i => aeval ξ (a i) / aeval ξ b) ∧ W ≠ ⊥ ∧ w909576 w687479 W
def v566686 (K : IntermediateField ℚ w687479) (X : Set (Fin N → w687479)) : Set (Fin N → w687479) := {x ∈ X | ∀ i, x i ∈ K}
end
def w096640 (p : ∀ {N : ℕ}, ℕ → ℕ → IntermediateField ℚ w687479 → Set (Fin N → w687479) → Prop) : Prop :=
  ∀ N δ d : ℕ, ∃ B, ∀ K : IntermediateField ℚ w687479, Module.rank ℚ K ≤ d → ∀ X : Set (Fin N → w687479), v468098 δ X → p δ B K X

def v419420 : Prop := w096640 fun δ B K X => w685947 δ X →
  ∃ P, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧ ∀ x ∈ v566686 K X, eval x P = 0
def v748001 : Prop := ∀ μ : ℕ → ℕ, w096640 fun _ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ v566686 K X ⊆ ⋃₀ 𝒵 ∧
  ∀ Z ∈ 𝒵, w508020 X Z ∧ ∃ e ≤ B, v468098 e Z ∧ ¬ w685947 (μ e) Z
def v028199 : Prop := w096640 fun {N} _ B K X => (∀ (L : Type) [Field L] [Algebra w687479 L] (ξ : Fin N → L),
  (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → w909576 w687479 (adjoin w687479 (Set.range ξ))) → (v566686 K X).encard ≤ B
def w836867 : Prop := ∀ δ d : ℕ, ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K] (q : Polynomial K), Module.finrank ℚ K ≤ d →
  Squarefree q → q.natDegree ∈ Set.Icc 5 δ → {p : K × K | p.2 ^ 2 = q.eval p.1}.encard ≤ B

def v868193 : Prop := w664009 ∧ w444992 ∧ v850837
def v690086 : Prop := v868193 ∧ v419420 ∧ v748001 ∧ v028199 ∧ w836867

end w803620
