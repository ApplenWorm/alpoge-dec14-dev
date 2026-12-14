import P.M69035

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w731238.w893160
open w357961 w357961.w075803 w357961.w560388 w357961.w560388.w779380 w357961.w560388.w846893 w439130.w906888
open w357961.w080701 (w702044 w630197)

theorem w466211 : w304214 := by
  intro w285490 hMod w760459 w824851 w115507 w820485 w236765 w664007 ι _ _ dep p _ _ W n ζ ξ κ l E P ok w469651 s hp w578199 hcont
    hunif
  obtain ⟨d, D, m, hm⟩ := w820485 dep p W n ζ ξ κ l E P s hMod w824851 hp w578199 hcont hunif ok
  obtain ⟨h, χ, w574495, w592256⟩ := w115507 dep p W.M κ d.w281695 P D m w285490 ok w469651
  refine ⟨d, D, m, h, fun y hy T hT => ⟨fun a => ?_, ?_⟩⟩
  · exact w236765 dep p W n ζ ξ κ l E d P w760459 hcont ok _ T a hT
  · obtain ⟨x, hx⟩ := w664007 dep p D y
    exact ⟨x, χ y, w574495 y, w592256 x y hx, fun d' a ha => hm y hy x hx T hT d' a ha⟩

end w439130.w906888.w731238.w893160
