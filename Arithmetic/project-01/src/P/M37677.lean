module

public import P.M06785
public import P.M47655

@[expose] public section

noncomputable section

namespace w439130.w611278

def w698107 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ),
    (∃ c, w667951 M τ c ≠ 0) → (∃ c, w304546 M τ z₀ c ≠ 0) →
      ∃ O ∈ nhds (w200916 M τ z₀), ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
        (s r : ℂ), w011706 M τ' z s r ∈ O → s ≠ 0 ∧ r ≠ 0

def w533465 : Prop :=
  ∀ g M : ℕ, ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
    w011706 M p.1 p.2.1 p.2.2.1 p.2.2.2) {p | w137641 p.1}

def w255374 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), w137641 τ →
      (∃ c, w304546 M τ z₀ c ≠ 0) →
      ∃ K : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ), IsCompact K ∧
        (∀ p ∈ K, w137641 p.1) ∧ ∃ O ∈ nhds (w200916 M τ z₀),
          ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ), w137641 τ' →
            w011706 M τ' z s r ∈ O →
            ∃ p ∈ K, w011706 M p.1 p.2.1 p.2.2.1 p.2.2.2 = w011706 M τ' z s r

def w912035 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), w137641 τ →
      (∃ c, w304546 M τ z₀ c ≠ 0) →
      ∀ p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ, w137641 p.1 →
        w011706 M p.1 p.2.1 p.2.2.1 p.2.2.2 = w200916 M τ z₀ →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ q in nhds p, w137641 q.1 →
          ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), w137641 τ'' ∧
            w011706 M τ'' z' s' r' = w011706 M q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
            (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
            ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε

def w027781 : Prop :=
  w533465 → w255374 → w912035 →
    w253913

def w193072 : Prop :=
  w676422 → w566916 → w533293 → w253913

end w439130.w611278
