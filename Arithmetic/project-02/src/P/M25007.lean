module

public import P.M22139

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry w596018

theorem w185843 : w279274 := by
  intro _ w578988 w158503 k _ _ V x hx c y hy
  obtain ⟨h, hgen⟩ := w578988 k V x hx c y hy
  refine ⟨h, fun ω ⟨T, e, a, hω⟩ => ?_⟩
  obtain ⟨s, hs⟩ := w158503 k V.K (V.X.presheaf.stalk x) V.dim (fun i => y (Fin.cast h.symm i))
    hgen T e a
  exact ⟨s, hω.trans hs⟩

end w439130.V.w052580
