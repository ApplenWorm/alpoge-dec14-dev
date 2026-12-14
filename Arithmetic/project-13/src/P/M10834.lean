import P.M69035

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w731238.w893160
open w357961 w357961.w075803 w357961.w560388 w357961.w560388.w779380 w357961.w560388.w846893 w439130.w906888
open w357961.w080701 (w702044 w630197)

theorem w070720 : w411783 := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E P s w432643 w868228 hp2 w578199 hcont hunif w112801
  obtain ⟨d, c, w000881⟩ := w868228 p W n ζ ξ κ l dep E s hp2 w578199 hcont hunif
  obtain ⟨D, ⟨u, hu⟩, w245098⟩ := (w000881.and (w432643 p (v973332 dep) (w957165 dep) W.M κ d.w281695 P w112801 c)).exists
  obtain ⟨m, hm⟩ := w245098 u
  refine ⟨d, D, m, fun y hy x hx T hT d' a ha => ?_⟩
  refine hm x (v834982 dep T) _ hT (fun b => ?_) d' a ha
  exact hu y hy x hx (v834982 dep T) b
