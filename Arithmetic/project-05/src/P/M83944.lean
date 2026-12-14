module
public import P.M09024

@[expose] public section

noncomputable section
namespace w439130.V.w052580
open MvPolynomial w439130.V.w618655

def w853994 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ) (A : Subalgebra k K),
  A.FG → w502629 k K n → ringKrullDim A ≤ n

def w463868 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (n N : ℕ) (A : Subalgebra k K) (a : Fin N → A), Algebra.adjoin k (Set.range a) = ⊤ → w502629 k K n →
    (∀ y : K, ∃ b s : K, b ∈ A ∧ s ∈ A ∧ s ≠ 0 ∧ y = b / s) → ∀ (m : Ideal A) [m.IsMaximal],
      IsRegularLocalRing (Localization.AtPrime m) →
        ∃ (g : Fin (N - n) → MvPolynomial (Fin N) k) (e : Fin (N - n) ↪ Fin N),
          (∀ i, aeval a (g i) = 0) ∧ aeval a (Matrix.of fun i j => pderiv (e j) (g i)).det ∉ m

def w111808 : Prop := w853994 → w463868

def w884124 : Prop := ∀ (K : Type) [Field K] [CharZero K] (a n N : ℕ) (y : Fin a → K) (x : Fin N → K),
  gen (Sum.elim y x) = ⊤ → ∀ (g : Fin (N - n) → MvPolynomial (Fin N) (gen y)) (e : Fin (N - n) ↪ Fin N),
    (∀ i, aeval x (g i) = 0) → aeval x (Matrix.of fun i j => pderiv (e j) (g i)).det ≠ 0 →
      ∃ A : w624375 y n, ∀ O : ValuationSubring K, (∀ c ∈ gen y, c ∈ O) → (∀ i, x i ∈ O) →
        (aeval x (Matrix.of fun i j => pderiv (e j) (g i)).det)⁻¹ ∈ O → ∀ i, A.x i ∈ O

def w670096 : Prop := w463868 → w884124 → w101337

end w439130.V.w052580
