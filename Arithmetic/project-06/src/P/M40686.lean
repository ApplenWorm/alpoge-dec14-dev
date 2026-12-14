module
public import P.M73417
public import P.M52396

@[expose] public section

namespace w439130.w642147.w451509

def w079102 (k : ℕ) : ℕ := 2 * (k + 2) ^ 2 * (6 * k + 7) + 2 * (k + 2) * (3 * k + 5)

def w582991 (N k : ℕ) : ℕ := N * (k + 2).choose 2

def w988347 (N k : ℕ) : ℕ := 3 * (3 * k + 4) * w582991 N k

def w553742 (N k K : ℕ) : ℕ := 3 * w582991 N k * (w079102 k + K * (3 * k + 4))

def w095311 (N k e K C : ℕ) : ℕ :=
  3 * w582991 N k * (w079102 k * e + 2 * (w553742 N k K + 1) * e + K * ((3 * k + 4) * e + e) + C) + e

noncomputable section

open NumberField Height IsDedekindDomain Real Module w439130.w642147

def w810878 : Prop :=
  ∀ (k : ℕ) (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L) (x x₀ : L), w065634 ρ →
    w941099 ρ x ≠ 0 → w941099 ρ x₀ ≠ 0 → logHeight₁ x₀ ≤ logHeight₁ x →
      w341241 (w544684 ρ ∪ w600003 ρ x₀) ≤ w079102 k * (w937487 ρ x + finrank ℚ L)

def w046136 : Prop :=
  ∀ N k e K C : ℕ, w772194 N (k + 2) → ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e →
    ∀ ρ : Fin (k + 1) → L, w065634 ρ → ∀ (x₀ : L) (x : Fin (w553742 N k K + 1) → L), w941099 ρ x₀ ≠ 0 →
      (∀ i, w941099 ρ (x i) ≠ 0 ∧ (∃ z : L, z ^ N * w941099 ρ x₀ = w941099 ρ (x i)) ∧
        logHeight₁ x₀ ≤ logHeight₁ (x i) ∧
        log |(discr L : ℝ)| ≤ K * (logHeight₁ (x i) + w127683 ρ + e)) →
      ∑ i, w937487 ρ (x i) ≤ w341241 (w544684 ρ ∪ ⋃ i, w600003 ρ (x i)) +
          1 / ((w988347 N k : ℝ) + 1) * (∑ i, logHeight₁ (x i) + w127683 ρ) + log |(discr L : ℝ)| + C →
        logHeight₁ (x 0) ≤ w095311 N k e K C

def w364484 : Prop := w810878 → w046136

end

end w439130.w642147.w451509
