module
public import P.M34241

@[expose] public section

namespace w439130.w859866.w451509
open Polynomial

def w914053 (Cb : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (f : ℤ[X]) (H A : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    w573000 (3 * f.natDegree) (1 / 4) A → ∀ X : ℕ,
      (w233150 f X : ℝ) ≤ (Cb f.natDegree H A : ℝ) * (X : ℝ) ^ (1 - 1 / ((8 * f.natDegree * (A + 1) : ℕ) : ℝ))

def w750415 (S : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (f : ℤ[X]) (H k N Cb : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    2 ≤ k → 8 ≤ N → (∀ X : ℕ, (w233150 f X : ℝ) ≤ (Cb : ℝ) * (X : ℝ) ^ (1 - 1 / (N : ℝ))) → ∀ X : ℕ,
      |(w341782 f k X : ℝ) - w651094 f k * X| ≤ (S f.natDegree H k N Cb : ℝ) * (X : ℝ) ^ (1 - 1 / ((2 * N : ℕ) : ℝ))

end w439130.w859866.w451509
