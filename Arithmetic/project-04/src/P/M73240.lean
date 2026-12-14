module
public import P.M40513

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

def w346751 : Prop :=
  ∀ g : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, 0 < M → 4 ∣ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (μ : ℝ) (e : Equiv.Perm (w935068 g M))
      (e' : Equiv.Perm (w935068 g 2)), w149763 c τ' ∧ 0 < μ ∧
      (∀ a s, w804087 a s → w804087 (e a) (e' s)) ∧
      (∀ a, ‖w667951 M τ a‖ = μ * ‖w667951 M τ' (e a)‖) ∧
      ∀ f : Frame g M, ‖w593078 M τ f‖ = μ ^ w277345 g * ‖w593078 M τ' (e ∘ f)‖

def w326662 (g M : ℕ) : Prop :=
  ∀ (T : ℕ) (P : MvPolynomial (w935068 g M) ℚ),
    P.IsHomogeneous (w277345 g * T) →
    (∃ C : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
      ‖MvPolynomial.aeval (w667951 M τ) P‖ ≤ C * ‖w593078 M τ‖ ^ T) →
    ∃ (m : ℕ) (Q : ℕ → MvPolynomial (Frame g M) ℚ), (∀ j, (Q j).IsHomogeneous (j * T)) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
        MvPolynomial.aeval (w667951 M τ) P ^ m + ∑ j ∈ Finset.range m,
          MvPolynomial.aeval (w593078 M τ) (Q (m - j)) * MvPolynomial.aeval (w667951 M τ) P ^ j = 0

def w396600 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → w326662 g M

end w439130.w611278
