module
public import P.M52362
public import P.M19707

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial w439130.V.w618655 w387988.w233111

def w101778 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K],
  w030724 F K → 2 ≤ w236986 F K → (v566686 F K).encard ≤ G (w236986 F K + finrank ℚ F)

def w669514 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K],
  w030724 F K → 2 ≤ w236986 F K → G (w236986 F K) < (v566686 F K).encard →
    ∃ (P : F[X][X]) (t y : K), w887255 P t y ∧ w027929 P (G (w236986 F K)) ∧
      v319926 P ≤ G (w236986 F K + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w174758 (G : ℕ → ℕ) : Prop := ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] (K : Type) [Field K]
  [Algebra F K] (P : F[X][X]) (t y : K), w030724 F K → 2 ≤ w236986 F K → w887255 P t y → w027929 P n → P.IsPrimitive →
    {p : F × F | P.evalEval p.1 p.2 = 0}.encard ≤ G (n + finrank ℚ F)

def w171614 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ (T : Set F) (H : ℝ), IntermediateField.adjoin ℚ T = ⊤ → 0 ≤ H → (∀ x ∈ T, w351061.ht x ≤ H) →
    Real.log |(discr F : ℝ)| ≤ G (finrank ℚ F) * (1 + H)) ∧
  ∀ H : ℕ, {x : F | w351061.ht x ≤ H}.encard ≤ G (finrank ℚ F + H)

def w302933 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → w171614 G'

def w602133 : Prop := ∀ G G' : ℕ → ℕ, v383889 5 G G' →
  (w054166 G → w669514 G') ∧ (w607234 G → w101778 G' ∧ w174758 G')

end w387988.w897473
