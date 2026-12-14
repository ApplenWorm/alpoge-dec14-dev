module
public import P.M08298

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w963775

open w883580 w357961 w903466 w920300.v477383

theorem w186290 {w : w883580.w178017} {Γ : Type} [Fintype Γ] {y : w889322 w Γ} {R R' o : ℝ} (h : w790130 y R o)
    (hR : R ≤ R') : w790130 y R' o := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.mono hR, hd⟩

end w920300.v468098.w963775
