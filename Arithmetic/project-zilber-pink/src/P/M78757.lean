module
public import P.M49949
public import P.M99757
public import P.M21670

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial

def w537183 (g M : ℕ) : Set (w935068 g M ⊕ Frame g M → ℂ) :=
  {x | ∃ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ ∧ ∃ s : ℂ,
    x = Sum.elim (fun c => s * w667951 M τ c) (fun f => s ^ w277345 g * w593078 M τ f)}

def w351290 (g M : ℕ) : Ideal (MvPolynomial (w935068 g M ⊕ Frame g M) ℂ) :=
  vanishingIdeal ℂ (w537183 g M)

def w436434 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), w137641 τ → ∃ ε : ℝ, 0 < ε ∧
    (∀ t : w574215 g → ℂ, ‖t‖ < ε → w137641 (w730529 τ t)) ∧
    ∀ f : Frame g M,
      ContDiffOn ℂ 1 (fun t => w593078 M (w730529 τ t) f) (Metric.ball 0 ε)

def w815292 : Prop :=
  ∀ g M : ℕ, (w351290 g M).IsPrime

def w149920 : Prop :=
  w555604 → w436434 → w815292

def w842130 : Prop :=
  ∀ (g M : ℕ) (q : Fin (g * (g + 1) / 2 + 2) → MvPolynomial (w935068 g M ⊕ Frame g M) ℂ),
    ∃ R : MvPolynomial (Fin (g * (g + 1) / 2 + 2)) ℂ, R ≠ 0 ∧ aeval q R ∈ w351290 g M

def w144771 : Prop :=
  w638157 → w842130

def w280934 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ closure (w537183 g M),
      (∃ T : Finset (w935068 g M), w699993 M T ∧
        eval (fun c => x (Sum.inl c)) (w787330 T) ≠ 0) → x ∈ w537183 g M

def w779545 : Prop :=
  w826121 → w676422 → w720074 → w555604 →
    w436434 → w796858 → w280934

def w437295 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ zeroLocus ℂ (w351290 g M),
      (∃ T : Finset (w935068 g M), w699993 M T ∧
        eval (fun c => x (Sum.inl c)) (w787330 T) ≠ 0) → x ∈ w537183 g M

def w033492 : Prop :=
  w815292 → w842130 → w277443 →
    w555604 → w436434 → w280934 → w221952 →
      w761454 → w587018 → w816565 → w437295

def w313833 : Prop :=
  w437295 → w446931 → w738488

end w439130.w611278
