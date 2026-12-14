module
public import P.M06465

@[expose] public section

namespace w439130.w642147.w451509

open NumberField Height Real Module Polynomial w439130.w642147

def w984597 (B : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N s d : ℕ, w741546 N s → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = s → (w941988 N f).encard ≤ B N s d

def w415679 (S : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N k e : ℕ, w772194 N (k + 2) → w636504 N k e (S N k e)

def v549297 (N k e K B : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L, w065634 ρ →
    ∀ (x₀ : L) (Y : Finset L), w941099 ρ x₀ ≠ 0 →
      (∀ x ∈ Y, w941099 ρ x ≠ 0 ∧ (∃ z : L, z ^ N * w941099 ρ x₀ = w941099 ρ x) ∧
        logHeight₁ x₀ ≤ logHeight₁ x ∧ log |(discr L : ℝ)| ≤ K * (logHeight₁ x + w127683 ρ + e)) →
      Y.card ≤ B

def w430944 (U : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N k e K : ℕ, w772194 N (k + 2) → v549297 N k e K (U N k e K)

def w564757 (S : ℕ → ℕ → ℕ → ℕ) (N s d : ℕ) : ℕ :=
  N * ∑ e ∈ Finset.range (d * s.factorial + 1), (S N (s - 2) e + S N (s - 3) e) + s

def w102606 (U : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ) (N k e : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (e + 1), U N k m (C m * (2 * k + 6))

end w439130.w642147.w451509
