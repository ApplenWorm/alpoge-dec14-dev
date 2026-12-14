module
public import P.M91011
public import P.M73732

@[expose] public section

noncomputable section

namespace w439130.w642147

open NumberField Height IsDedekindDomain Real Module Polynomial w439130.w203918

def w772194 (N r : ℕ) : Prop := 2 ≤ N ∧ r + 1 < N / Nat.gcd N r * (r - 1)

def w741546 (N s : ℕ) : Prop := if N ∣ s then w772194 N (s - 1) else w772194 N s

def w941988 {F : Type} [Field F] (N : ℕ) (f : F[X]) : Set (F × F) := {p | p.2 ^ N = f.eval p.1}

def w142183 : Prop :=
  ∀ N s d : ℕ, w741546 N s → ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = s → (w941988 N f).encard ≤ B

section Roots

variable {L : Type} [Field L] {k : ℕ}

def v852754 (ρ : Fin (k + 1) → L) : Fin (k + 2) → L := Fin.cons 0 ρ

def w065634 (ρ : Fin (k + 1) → L) : Prop := ρ 0 = 1 ∧ Function.Injective (v852754 ρ)

def w941099 (ρ : Fin (k + 1) → L) (x : L) : L := ∏ a, (x - v852754 ρ a)

def w452056 (ρ : Fin (k + 1) → L) (x : L) : L :=
  (∏ a, (x - v852754 ρ a)⁻¹) *
    ∏ p ∈ Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 < p.2),
      ((x - v852754 ρ p.1)⁻¹ - (x - v852754 ρ p.2)⁻¹)

variable [NumberField L]

def w937487 (ρ : Fin (k + 1) → L) (x : L) : ℝ := logHeight fun a => (x - v852754 ρ a)⁻¹

def w127683 (ρ : Fin (k + 1) → L) : ℝ := ∑ j, logHeight₁ (ρ j)

def w544684 (ρ : Fin (k + 1) → L) : Set (HeightOneSpectrum (𝓞 L)) :=
  {v | ∃ a b, a ≠ b ∧ w698702 v (v852754 ρ a - v852754 ρ b) ≠ 0}

def w600003 (ρ : Fin (k + 1) → L) (x : L) : Set (HeightOneSpectrum (𝓞 L)) :=
  {v | ∃ a, w698702 v (x - v852754 ρ a) ≠ 0}

def w341241 (S : Set (HeightOneSpectrum (𝓞 L))) : ℝ := ∑ᶠ v ∈ S, w370835 v

end Roots

def w636504 (N k e B : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L, w065634 ρ →
    ∀ (c : L) (X : Finset L), (∀ x ∈ X, w941099 ρ x ≠ 0 ∧ ∃ y : L, y ≠ 0 ∧ y ^ N = c * w941099 ρ x) →
      X.card ≤ B

def v265048 (N k e : ℕ) : Prop := ∃ B : ℕ, w636504 N k e B

def w399436 (N k e : ℕ) (κ : ℝ) : Prop :=
  ∃ B : ℕ, ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L, w065634 ρ →
    ∀ (x₀ : L) (Y : Finset L), w941099 ρ x₀ ≠ 0 →
      (∀ x ∈ Y, w941099 ρ x ≠ 0 ∧ (∃ z : L, z ^ N * w941099 ρ x₀ = w941099 ρ x) ∧
        logHeight₁ x₀ ≤ logHeight₁ x ∧ log |(discr L : ℝ)| ≤ κ * (logHeight₁ x + w127683 ρ + e)) →
      Y.card ≤ B

end w439130.w642147
