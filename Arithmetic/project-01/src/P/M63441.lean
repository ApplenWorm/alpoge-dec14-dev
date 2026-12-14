import P.M50963
import P.M05916

noncomputable section

open MvPolynomial IntermediateField w675311.w785506 w675311.w335229

namespace w675311.w600454

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n m : ℕ}

def w323972 (O : ValuationSubring K) (u : Fin n → K) (i : Fin n) (D : Fin n → Derivation k K K) : Prop :=
  IsTranscendenceBasis k u ∧ (Matrix.of fun a b => D a (u b)) = 1 ∧ (∀ a, O.valuation a < 1 ↔ a / u i ∈ O) ∧
    ∀ P : MvPolynomial (Fin n) k, P ≠ 0 → i ∉ P.vars → O.valuation (aeval u P) = 1

variable (k) in
def w026503 (μ : ValuationSubring K → ℕ) (z : Fin n → K) (π : (Fin m → Fin n) → K) : Prop :=
  ∀ O u i (D : Fin n → Derivation k K K), w323972 O u i D → ∀ (I : Fin m → Fin n) (c : ℕ),
    c = (Finset.univ.filter fun s => I s = i).card → (∑ J, π J * ∏ s, D (I s) (z (J s))) * u i ^ (c - c ⌈/⌉ μ O) ∈ O

variable (k) in
def w232148 (μ : ValuationSubring K → ℕ) (z : Fin n → K) (M : ℕ) (g : K) : Prop :=
  ∀ O u i (D : Fin n → Derivation k K K), w323972 O u i D →
    g * (Matrix.of fun a b => D a (z b)).det ^ M * u i ^ (M - M ⌈/⌉ μ O) ∈ O

def w277772 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra (AlgebraicClosure ℚ) k] [Algebra k K] (n m q : ℕ)
  (z : Fin n → K) (y : Fin q → K) (μ : ValuationSubring K → ℕ) (π : (Fin m → Fin n) → K),
  (⊤ : IntermediateField (AlgebraicClosure ℚ) k).FG → adjoin k (Set.range y) = ⊤ → IsTranscendenceBasis k z →
  (∀ O, (∀ i, y i ∈ O) → μ O = 1) → {O | ¬ (∀ i, y i ∈ O) ∧ μ O ≠ 0}.Finite → π ≠ 0 → w026503 k μ z π →
  (∀ a, w026503 k μ z (z a • π)) → ∃ M > 0, ∃ g ≠ 0, w232148 k μ z M g ∧ ∀ a, w232148 k μ z M (g * z a)

def Base : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (A : Subalgebra ℚ K) [IsFractionRing A K]
  (I : Ideal (MvPolynomial (Fin N) A)), A.FG → w403748.w755449 n I →
  (∀ f, f ∈ I ↔ v795985 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) →
  (∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), w199692 (I.map (map (algebraMap A K))) x →
    GT.w909576 K R) → ∃ (p M : ℕ) (τ : Fin p → K) (f : K) (χ : MvPolynomial (Fin (n + 1)) K),
    AlgebraicIndependent ℚ τ ∧ f ≠ 0 ∧ χ ≠ 0 ∧ (∀ α, χ.coeff α ∈ adjoin ℚ (Set.range τ)) ∧
    (∃ (R : Type) (_ : Field R) (_ : Algebra (AlgebraicClosure K) R) (x : Fin N → R) (t : Fin (n + 1) → R),
      w199692 (I.map (map (algebraMap A (AlgebraicClosure K)))) x ∧ adjoin (AlgebraicClosure K) (Set.range t) = ⊤ ∧
        aeval t (map (algebraMap K (AlgebraicClosure K)) χ) = 0) ∧
    ∀ O : ValuationSubring K, (∀ c : ℚ, (c : K) ∈ O) → ∃ ρ, w341306.Frame ℚ O {z | (A : Set K) ⊆ O → O.valuation z = 1} τ ρ ∧
      f * ρ ^ M ∈ O ∧ ∀ a, f * τ a * ρ ^ M ∈ O

def v849713 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a b, 0 < a → v804745 a b fun N d r => (2 * r) ^ G (N + d + a + b)

end w675311.w600454
