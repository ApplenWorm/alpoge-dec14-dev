module
public import P.M48449
public import P.M15260

@[expose] public section

noncomputable section

namespace w387988

open Real Polynomial w351061

def w601914 : Prop :=
  ∀ n : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    f.natDegree ≤ n → n ≤ f.natDegree + 1 → ∀ w810378 : ℝ, 2 ≤ w810378 → (∀ i, |(f.coeff i : ℝ)| ≤ w810378) →
      ∀ a b : ℤ, IsCoprime a b → w009707 n f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - ε) ≤ w810378 ^ A * |((w009707 n f a b : ℤ) : ℝ)|

def w843816 : Prop := w345138.w439476 → w601914

end w387988
