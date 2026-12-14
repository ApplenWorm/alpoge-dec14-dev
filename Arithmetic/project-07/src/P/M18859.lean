module
public import P.M45999
public import P.M53298

@[expose] public section

noncomputable section
namespace w439130.w843312
open NumberField Height Module

def w887255 (F K : Type) [Field F] [Field K] [Algebra F K] (n : ℕ) (t y : K) (c : Fin (n + 1) × Fin (n + 1) → F) :
    Prop :=
  Transcendental F t ∧ IntermediateField.adjoin F {t, y} = ⊤ ∧ c ≠ 0 ∧
    ∑ p, algebraMap F K (c p) * t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ) = 0

def v379426 (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (n : ℕ) (h : ℝ) : Prop :=
  ∃ (t y : K) (c : Fin (n + 1) × Fin (n + 1) → F), w887255 F K n t y c ∧ logHeight c ≤ h

def w887588 : Prop := ∀ g : ℕ, 2 ≤ g → ∀ (F : Type) [Field F] [NumberField F], ∃ B : ℕ,
  ∀ (K : Type) [Field K] [Algebra F K], w106222 F K → w236986 F K = g → (w627467 F K).encard ≤ B

def v176223 : Prop := ∀ g : ℕ, 2 ≤ g → ∃ N n : ℕ, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K], w106222 F K → w236986 F K = g →
    (N : ℕ∞) < (w627467 F K).encard → v379426 F K n (C * (1 + Real.log |(discr F : ℝ)|))

def w165611 : Prop := ∀ g : ℕ, 2 ≤ g → ∀ d : ℕ, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K], w106222 F K → w236986 F K = g →
    (w627467 F K).encard ≤ B

def v689195 (𝒟 : Set ℕ) : Prop := w439130.V.w389554 𝒟 fun C L => C * (1 + L)

def w564828 : Prop := ∀ d : ℕ, w439130.V.w389554 {d} fun C L => L + C

end w439130.w843312
