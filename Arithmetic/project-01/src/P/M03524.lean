import P.M50963
import P.M27466

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module w341306.w063834 w675311.w785506 w675311.w335229

namespace w675311.w124916

variable {N N' : ℕ} (K : Type) {R : Type} [Field K] [Field R] [Algebra K R]

def v349236 (x : Fin N → R) (O : ValuationSubring R) : Set R := {a | ∃ (f g : MvPolynomial (Fin N) K) (m : ℕ) (l : Fin N),
  f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ x l ≠ 0 ∧ (∀ j, x j / x l ∈ O) ∧ O.valuation (aeval x g / x l ^ m) = 1 ∧
    a = aeval x f / aeval x g}

def w590309 (x : Fin N → R) (x' : Fin N' → R) : Prop :=
  ∀ O : ValuationSubring R, (∀ c, algebraMap K R c ∈ O) → v349236 K x O = v349236 K x' O

def w363542 (n : ℕ) (x : Fin N → R) (ψ : Fin N' → R) : Prop := ∃ (z : Fin n → R) (D : Fin n → Derivation K R R) (m : ℕ),
  IsTranscendenceBasis K z ∧ (Matrix.of fun i j => D i (z j)) = 1 ∧ 0 < m ∧ (∀ i, GT.v703907 D m (ψ i)) ∧
    ∀ O : ValuationSubring R, (∀ c, algebraMap K R c ∈ O) → ∃ i, ∀ u : Fin n → R, (∀ j, u j ∈ v349236 K x O) →
      O.valuation (Matrix.of fun i j => D i (u j)).det ^ m ≤ O.valuation (ψ i)

variable {K}

def w926949 (I J : Ideal (MvPolynomial (Fin N) K)) : Prop := ∃ (R : Type) (_ : Field R) (_ : Algebra K R)
  (x x' : Fin N → R), w199692 I x ∧ w199692 J x' ∧ w590309 K x x'

def w329193 (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  w403748.w755449 n I ∧ (∀ f, f ∈ I ↔ v795985 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) ∧
    ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), w199692 I x →
      ∃ (r : ℕ) (ψ : Fin r → R), w363542 K n x ψ ∧ w590309 K x ψ

def w039790 (d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) : Prop := w692003 2 d I ∧
  ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), w199692 I x → ∃ (r : ℕ) (ψ : Fin r → R), w363542 K 2 x ψ

def w833705 (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  w329193 n d I ∨ n = 2 ∧ w039790 d I

def v028199 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))), ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
    (T.card : ℝ) ≤ Real.exp (G (N + d + finrank ℚ K) * v966035 S) ∧
      ∀ I, w833705 n d I → w774226 n S I → ∃ J ∈ T, w926949 I J

def w730643 : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (T : Finset K), (⊤ : IntermediateField ℚ K).FG →
  ∃ s : Finset (Ideal (MvPolynomial (Fin N) K)), ∀ I, w833705 n d I →
    (∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → w403748.w856574 n O I) → ∃ J ∈ s, w926949 I J

def v338195 : Prop := ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (MvPolynomial (Fin N) K)),
  0 < a → 0 < b → w887255 n d a b I → w329193 n d I

end w675311.w124916
