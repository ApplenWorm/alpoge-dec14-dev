module
public import P.M09629

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial w439130.V.w618655 w387988.w233111

def w814894 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : Type) [Field K]
  [Algebra F K], w030724 F K → 2 ≤ w236986 F K → G (w236986 F K) < (v566686 F K).encard →
    ∃ (P : F[X][X]) (t y : K), w887255 P t y ∧ w027929 P (12 * w236986 F K ^ 3) ∧
      v319926 P ≤ G (w236986 F K + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w061281 : Prop := w016441 w110500 → ∀ G G', Lift G G' → w483801 G → w011086 G →
  w054166 G → w814894 G'

end w387988.w897473
