import P.M43846

noncomputable section

open MvPolynomial w675311.w403748 w675311.w785506

namespace w675311.w967190

def v849713 (a b : ℕ) : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (T : Finset K),
  (⊤ : IntermediateField ℚ K).FG → ∃ s : Finset (Ideal (MvPolynomial (Fin N) K)), ∀ I, w887255 n d a b I →
    w958147 I → (∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → w856574 n O I) →
      ∃ g : GL (Fin N) K, move g I ∈ s

def v502029 : Prop := ∀ a, 0 < a → v849713 a 0

def w695740 : Prop := ∀ a b, 0 < a → 0 < b → v849713 a b

def v407544 {N : ℕ} {K : Type} [Field K] (n d : ℕ) (T : Finset K) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  w755449 n I ∧ (∀ f, f ∈ I ↔ v795985 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) ∧
    (∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), w199692 I x → GT.w909576 K R) ∧
      ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → w856574 n O I

def w206673 : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (T : Finset K), (⊤ : IntermediateField ℚ K).FG →
  ∃ s : Finset (Ideal (MvPolynomial (Fin N) K)), ∀ I, v407544 n d T I → ∃ J ∈ s, v405209 K I J

end w675311.w967190
