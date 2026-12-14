module
public import P.M06465
public import P.M46181

@[expose] public section

noncomputable section

namespace w439130.w642147

open NumberField Height IsDedekindDomain Real Module w439130.w203918

def w354603 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (k : ℕ) (ρ : Fin (k + 1) → L) (x : L), w065634 ρ → w941099 ρ x ≠ 0 →
    logHeight₁ x ≤ w937487 ρ x + finrank ℚ L * log 2 ∧
      w127683 ρ ≤ 3 * (k + 1) * (w937487 ρ x + finrank ℚ L * log 2)

def w000749 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (ρ : Fin (k + 1) → L) (x x₀ z : L)
    (v : HeightOneSpectrum (𝓞 L)), w065634 ρ → w941099 ρ x ≠ 0 → w941099 ρ x₀ ≠ 0 →
    z ^ N * w941099 ρ x₀ = w941099 ρ x → v ∉ w544684 ρ → v ∉ w600003 ρ x₀ → v ∈ w600003 ρ x →
    ∀ m : ℤ, (∀ a, m ≤ w698702 v (x - v852754 ρ a)⁻¹) →
      ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℤ) ≤
        w698702 v (w452056 ρ x) - ((k + 3).choose 2 : ℤ) * m

def w740857 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (k : ℕ) (ρ : Fin (k + 1) → L) (x : L)
    (T : Set (HeightOneSpectrum (𝓞 L))) (w : HeightOneSpectrum (𝓞 L) → ℕ), w065634 ρ → w941099 ρ x ≠ 0 →
    (∀ v ∈ T, ∀ m : ℤ, (∀ a, m ≤ w698702 v (x - v852754 ρ a)⁻¹) →
      (w v : ℤ) ≤ w698702 v (w452056 ρ x) - ((k + 3).choose 2 : ℤ) * m) →
    ∑ᶠ v ∈ T, (w v : ℝ) * w370835 v ≤
      ((k + 3).choose 2 : ℝ) * w937487 ρ x + ((k + 2).choose 2 : ℝ) * (finrank ℚ L * log 2)

def w994334 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (ρ : Fin (k + 1) → L) (x x₀ z : L), w065634 ρ →
    w941099 ρ x ≠ 0 → w941099 ρ x₀ ≠ 0 → z ^ N * w941099 ρ x₀ = w941099 ρ x →
    ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℝ) * w341241 (w600003 ρ x \ (w544684 ρ ∪ w600003 ρ x₀)) ≤
      ((k + 3).choose 2 : ℝ) * w937487 ρ x + ((k + 2).choose 2 : ℝ) * (finrank ℚ L * log 2)

def w337645 : Prop := w000749 → w740857 → w994334

def w563316 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (y : L), w341241 {v : HeightOneSpectrum (𝓞 L) | w698702 v y ≠ 0} ≤
    2 * logHeight₁ y

def w450669 : Prop := w785598 → w667333 → w762147 → w563316

def w006519 : Prop :=
  ∀ k : ℕ, ∃ c : ℝ, ∀ (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L) (x x₀ : L), w065634 ρ →
    w941099 ρ x ≠ 0 → w941099 ρ x₀ ≠ 0 → logHeight₁ x₀ ≤ logHeight₁ x →
      w341241 (w544684 ρ ∪ w600003 ρ x₀) ≤ c * (w937487 ρ x + finrank ℚ L)

def w478856 : Prop := w354603 → w563316 → w762147 → w006519

end w439130.w642147
