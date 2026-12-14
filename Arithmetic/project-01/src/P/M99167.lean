module
public import P.M93282

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669
open NumberField Height Module

def w071044 (M₀ : ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, 0 < M₀ g n ∧ ∀ M : ℕ, 0 < M → M₀ g n ∣ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y →
        2 * logHeight y ≤ ((g : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| + C g n M (finrank ℚ L)

end w439130.w611278.w960669
