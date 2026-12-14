module
public import P.M52362
public import P.M95752

@[expose] public section

noncomputable section
namespace w439130.w843312
open NumberField Module Polynomial w387988.w897473

def w845435 : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n : ℕ, ∀ (F : Type) [Field F] [CharZero F] (K : Type) [Field K]
  [Algebra F K], w030724 F K → w387988.w897473.w236986 F K = g → ∃ (G : F[X][X]) (t y : K), w387988.w897473.w887255 G t y ∧ w027929 G n

def w498825 : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K], w030724 F K → w106222 F K

def w719824 (𝒟 : Set ℕ) : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ d ∈ 𝒟, ∃ C : ℝ, 0 ≤ C ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K],
    w030724 F K → w387988.w897473.w236986 F K = g → ∀ (G : F[X][X]) (t y : K), w387988.w897473.w887255 G t y → w027929 G n →
      {O ∈ v566686 F K | ¬ ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
        w351061.ht a ≤ A * (v319926 G + 1 + C * (1 + Real.log |(discr F : ℝ)|))}.encard ≤ N

def w973825 (𝒟 : Set ℕ) : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n₀ : ℕ, ∀ (n : ℕ) (A η : ℝ), 0 < η → ∃ N : ℕ, ∀ d ∈ 𝒟,
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K],
    w030724 F K → w387988.w897473.w236986 F K = g → ∀ (G : F[X][X]) (t y : K), w387988.w897473.w887255 G t y → w027929 G n →
      ∀ J : ℝ, v319926 G ≤ J →
        (N : ℕ∞) < {O ∈ v566686 F K | ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
          w351061.ht a ≤ A * J}.encard →
        ∃ (G' : F[X][X]) (t' y' : K), w387988.w897473.w887255 G' t' y' ∧ w027929 G' n₀ ∧
          v319926 G' ≤ η * J + C * (1 + Real.log |(discr F : ℝ)|)

def w667407 : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K], w030724 F K →
  ∀ t : K, Transcendental F t → ∀ Z : Set F,
    {O ∈ v566686 F K | ∃ a ∈ Z, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1}.encard ≤
      finrank (IntermediateField.adjoin F {t}) K * Z.encard

def w343660 : Prop := w498825 → w846752 → w667407

def w568897 : Prop := ∀ (d : ℕ) (B : ℝ), ∃ k : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  {a : F | w351061.ht a ≤ B}.encard ≤ k

def w137948 : Prop := w439130.w165611.v286976 → w568897

def w174792 : Prop := w845435 → w667407 → w568897 → (∀ d : ℕ, w719824 {d}) →
  (∀ d : ℕ, w973825 {d}) → v998863

def w916351 : Prop := w845435 → w719824 Set.univ → w973825 Set.univ → w306612

end w439130.w843312
