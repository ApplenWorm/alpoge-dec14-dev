module
public import P.M18859
public import P.M15773
public import P.M07829

@[expose] public section

noncomputable section
namespace w439130.w843312
open NumberField Height Module

def w016441 : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n : ℕ, ∀ (F : Type) [Field F] [CharZero F] (K : Type) [Field K]
  [Algebra F K], w106222 F K → w236986 F K = g → ∃ (t y : K) (c : Fin (n + 1) × Fin (n + 1) → F), w887255 F K n t y c

def w547426 : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (n : ℕ) (t y : K)
  (c : Fin (n + 1) × Fin (n + 1) → F), w887255 F K n t y c → finrank (IntermediateField.adjoin F {t}) K ≤ n

def w627289 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (n n' : ℕ) (h : ℝ),
  n ≤ n' → v379426 F K n h → v379426 F K n' h

def w760895 (𝒟 : Set ℕ) : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ d ∈ 𝒟, ∃ C : ℝ, 0 ≤ C ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K],
    w106222 F K → w236986 F K = g → ∀ (t y : K) (c : Fin (n + 1) × Fin (n + 1) → F), w887255 F K n t y c →
      {O ∈ w627467 F K | ¬ ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
        logHeight₁ a ≤ A * (logHeight c + d + C * (1 + Real.log |(discr F : ℝ)|))}.encard ≤ N

def w388536 (𝒟 : Set ℕ) : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n₀ : ℕ, ∀ (n : ℕ) (A η : ℝ), 0 < η → ∃ N : ℕ, ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K],
    w106222 F K → w236986 F K = g → ∀ (t y : K) (c : Fin (n + 1) × Fin (n + 1) → F), w887255 F K n t y c →
      ∀ J : ℝ, logHeight c ≤ J →
        (N : ℕ∞) < {O ∈ w627467 F K | ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
          logHeight₁ a ≤ A * J}.encard →
        v379426 F K n₀ (η * J + C * (1 + Real.log |(discr F : ℝ)|))

def w846752 : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K], w106222 F K →
  ∀ (t : K) (n : ℕ), Transcendental F t → finrank (IntermediateField.adjoin F {t}) K ≤ n → ∀ Z : Set F,
    {O ∈ w627467 F K | ∃ a ∈ Z, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1}.encard ≤ n * Z.encard

def w632081 : Prop := w685269 → w846752

def w443094 : Prop := w016441 → w547426 → w627289 → w846752 → w439130.w165611.v286976 →
  (∀ d : ℕ, w760895 {d}) → (∀ d : ℕ, w388536 {d}) → w887588

def w249362 : Prop := w016441 → w627289 → w760895 Set.univ → w388536 Set.univ → v176223

end w439130.w843312
