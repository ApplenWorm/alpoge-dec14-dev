module
public import P.M13683

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual
open NumberField Module w681870

def w892818 : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : w864268 K)
  (m : w219925 K A.v777681 A.dim), m.v703907 → ∃ h : ℝ, m.w309385 = (finrank ℚ K * h : ℝ) ∧
    ∀ H, (v133500 K A.v777681 fun L' K' _ _ _ _ _ =>
      w249072 m (w170831 L' (𝓞 L') (m.w876779 L' K')) H) → h ≤ H

end w439130.w611278.Dual
