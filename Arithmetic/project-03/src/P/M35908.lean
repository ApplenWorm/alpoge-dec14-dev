module
public import P.M49949

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial

variable {g : ℕ}

def w938599 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → w935068 g M) : ℂ :=
  (Matrix.of fun s t : Option (Fin g) =>
    t.elim (w304546 M τ z (I s)) fun j =>
      fderiv ℂ (fun w => w304546 M τ w (I s)) z (Pi.single j 1)).det

def w399290 (g M : ℕ) : Set (w935068 g M ⊕ w935068 g M → ℂ) :=
  {x | ∃ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ ∧ ∃ (z : Fin g → ℂ) (s r : ℂ),
    x = Sum.elim (s • w453003 M τ) (r • fun c => w304546 M τ z c)}

def w211493 (g M : ℕ) : Ideal (MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ) :=
  vanishingIdeal ℂ (w399290 g M)

def w031885 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ zeroLocus ℂ (w211493 g M),
      (∃ T : Finset (w935068 g M), w699993 M T ∧
        eval (fun c => x (Sum.inl c)) (w787330 T) ≠ 0) →
      (∃ c : w935068 g M, x (Sum.inr c) ≠ 0) → x ∈ w399290 g M

def w639254 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), w137641 τ → ∃ ε : ℝ, 0 < ε ∧
    (∀ t : w574215 g → ℂ, ‖t‖ < ε → w137641 (w730529 τ t)) ∧
    ∀ c : w935068 g M,
      ContDiffOn ℂ 1 (fun p : (w574215 g → ℂ) × (Fin g → ℂ) =>
        w304546 M (w730529 τ p.1) p.2 c) (Metric.ball 0 ε ×ˢ Set.univ)

def w762915 : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → w700251 c τ →
      ∀ z : Fin g → ℂ, ∃ I : Option (Fin g) → w935068 g M, w938599 M τ z I ≠ 0

def w006818 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
      ∀ z : Fin g → ℂ, ∃ I : Option (Fin g) → w935068 g M, w938599 M τ z I ≠ 0

def w972625 : Prop :=
  w826121 → w676422 → w772475 → w639254 →
    w762915 → w006818

def w590959 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ closure (w399290 g M),
      (∃ T : Finset (w935068 g M), w699993 M T ∧
        eval (fun c => x (Sum.inl c)) (w787330 T) ≠ 0) →
      (∃ c : w935068 g M, x (Sum.inr c) ≠ 0) → x ∈ w399290 g M

def w292442 : Prop :=
  w826121 → w676422 → w772475 → w639254 →
    w796858 → w461697 → w590959

def w142711 : Prop :=
  ∀ g M : ℕ, (w211493 g M).IsPrime

def w074466 : Prop :=
  w639254 → w142711

def w808318 : Prop :=
  ∀ (g M : ℕ)
    (q : Fin (g * (g + 1) / 2 + g + 3) → MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ),
    ∃ R : MvPolynomial (Fin (g * (g + 1) / 2 + g + 3)) ℂ, R ≠ 0 ∧ aeval q R ∈ w211493 g M

def w139304 : Prop :=
  w142711 → w808318 → w277443 →
    w006818 → w555604 → w639254 → w590959 →
      w221952 → w761454 → w587018 →
        w816565 → w031885

end w439130.w611278
