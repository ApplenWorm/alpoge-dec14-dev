module
public import P.M48005
public import P.M81803
public import P.M13684

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial

def w772475 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (π : w935068 g M ≃ w935068 g M) (ζ : w935068 g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) ∧
      (∀ T : Finset (w935068 g M), w699993 M T → w699993 M (T.map π.toEmbedding)) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
        ∃ (s : ℂ) (A N : Matrix (Fin g) (Fin g) ℂ), s ≠ 0 ∧ IsUnit A.det ∧
          ∀ (z : Fin g → ℂ) (c : w935068 g M),
            w304546 M (w078386 γ τ) (A *ᵥ z) (π c) =
              s * ζ c * exp (Real.pi * I * (z ⬝ᵥ N *ᵥ z)) * w304546 M τ z c

def w582432 : Prop :=
  w826121 → w741458 → w757716 → w277865 →
    w772475

def w555604 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), w137641 τ → ∃ ε : ℝ, 0 < ε ∧
    (∀ t : w574215 g → ℂ, ‖t‖ < ε → w137641 (w730529 τ t)) ∧
    ∀ c : w935068 g M,
      ContDiffOn ℂ 1 (fun t => w667951 M (w730529 τ t) c) (Metric.ball 0 ε)

def w627609 : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → w700251 c τ →
      ∃ f : Frame g M, w593078 M τ f ≠ 0

def w598195 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → ∀ γ ∈ symplecticGroup (Fin g) ℤ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    (∃ f : Frame g M, w593078 M τ f ≠ 0) →
      ∃ f : Frame g M, w593078 M (w078386 γ τ) f ≠ 0

def w245309 : Prop :=
  w826121 → w772475 → w555604 →
    w598195

def w991497 : Prop :=
  w826121 → w676422 → w627609 →
    w598195 → w277443

def w796858 : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M → ∃ C δ : ℝ, 0 < δ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → w700251 c τ →
      (∃ c' : w935068 g M, δ ≤ ‖w667951 M τ c'‖) ∧
      (∀ c' : w935068 g M, ‖w667951 M τ c'‖ ≤ C) ∧
      ∀ T : Finset (w935068 g M), w699993 M T →
        ‖eval (w453003 M τ) (w787330 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

def w859163 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ closure (w479845 g M),
      (∃ T : Finset (w935068 g M), w699993 M T ∧ eval x (w787330 T) ≠ 0) →
        x ∈ w479845 g M

def w798566 : Prop :=
  w826121 → w676422 → w772475 → w555604 →
    w796858 → w859163

def w185192 : Prop :=
  ∀ g M : ℕ, (w405514 g M).IsPrime

def w493798 : Prop :=
  w555604 → w185192

def w597083 : Prop :=
  ∀ (g M : ℕ) (q : Fin (g * (g + 1) / 2 + 2) → MvPolynomial (w935068 g M) ℂ),
    ∃ R : MvPolynomial (Fin (g * (g + 1) / 2 + 2)) ℂ, R ≠ 0 ∧ aeval q R ∈ w405514 g M

def w505968 : Prop :=
  w185192 → w597083 → w277443 → w555604 →
    w859163 → w221952 → w761454 → w587018 →
      w816565 → w315798

def w461697 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), w137641 τ →
    ∀ z : Fin g → ℂ, ∃ c : w935068 g 2, w304546 2 τ z c ≠ 0

def w053349 : Prop :=
  w461697 → w446931

end w439130.w611278
