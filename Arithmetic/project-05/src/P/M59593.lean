module
public import P.M30877
public import P.M66040
public import P.M01450

@[expose] public section

namespace w439130.w859866.w451509
open Polynomial

def w058859 (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (f : ℤ[X]) (H k A : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    2 ≤ k → w439130.w000119.w706379 1 (3 * f.natDegree + 1) (1 / 4) A → ∀ X : ℕ,
      |(w341782 f k X : ℝ) - w651094 f k * X| ≤
        (C f.natDegree H k A : ℝ) * (X : ℝ) ^ (1 - w042680 f.natDegree A / 2)

def w776259 (Cb : ℕ → ℕ → ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (r H k A : ℕ) : ℕ :=
  S r H k (8 * r * (A + 1)) (Cb r H A)

def w489639 : Prop :=
  ∀ (Cb : ℕ → ℕ → ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ), w914053 Cb → w750415 S →
    w058859 (w776259 Cb S)

end w439130.w859866.w451509
