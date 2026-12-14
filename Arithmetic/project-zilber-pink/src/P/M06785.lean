module
public import P.M60257

@[expose] public section

noncomputable section

namespace w439130.w611278

def w253913 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), w137641 τ →
      (∃ c, w304546 M τ z₀ c ≠ 0) →
      ∀ ε : ℝ, 0 < ε → ∃ O ∈ nhds (w200916 M τ z₀),
        ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ), w137641 τ' →
          w011706 M τ' z s r ∈ O →
          ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), w137641 τ'' ∧
            w011706 M τ'' z' s' r' = w011706 M τ' z s r ∧
            (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
            ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε

def w407411 : Prop :=
  w031885 → w446931 → w253913 → w659538

end w439130.w611278
