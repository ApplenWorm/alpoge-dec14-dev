module
public import P.M68243
public import P.M95130

@[expose] public section

noncomputable section

namespace w387988

open Real Polynomial w351061

def w288033 : Prop :=
  ∃ η > (0 : ℝ), ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ m₁ m₂ m₃ : ℕ, x ≤ m₁ → m₁ < m₂ → m₂ < m₃ →
    (m₃ : ℝ) ≤ x + x ^ η → ¬ (w707597 (m₁ : ℤ) ∧ w707597 (m₂ : ℤ) ∧ w707597 (m₃ : ℤ))

def w201697 : Prop :=
  ∀ n : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    f.natDegree = n → ∀ w810378 : ℝ, 2 ≤ w810378 → (∀ i, |(f.coeff i : ℝ)| ≤ w810378) → ∀ a b : ℤ, IsCoprime a b →
      w808530 f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - ε) ≤ w810378 ^ A * |(w808530 f a b : ℝ)|

def w908048 : Prop := w345138.w439476 → w288033

def w272036 : Prop := w345138.w439476 → w201697

end w387988
