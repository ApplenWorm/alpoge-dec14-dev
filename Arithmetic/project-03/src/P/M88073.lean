module
public import P.M02036

@[expose] public section

noncomputable section
namespace w439130.w611278.w561494.w555590
open Dual
open scoped NNReal

def w205793 : Prop := ∀ (κ : Type) [Field κ] (K K' : Subfield κ) (g : ℕ) (T U : Fin g → κ), K ≤ K' →
  AlgebraicIndependent K U → AlgebraicIndependent K' T →
    (∀ j, IsAlgebraic (IntermediateField.adjoin K (Set.range T)) (U j)) → AlgebraicIndependent K' U

def w881732 : Prop := ∀ (Φ Ω : Type) [Field Φ] [Field Ω] [Algebra w687479 Φ] (l : Φ →+* Ω)
  (w : Valuation Ω ℝ≥0) (S : Set Φ), (∀ y ∈ S, w (l y) ≤ 1) → w778095 (w.comap l) Set.univ S →
    ∀ x, w (l x) ≤ 1 → w905897.w915798 w (l x) ∈ Subfield.closure (w905897.w915798 w '' (l '' S))

end w439130.w611278.w561494.w555590
