import P.M98472

noncomputable section
namespace w439130.w906888.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w630197)

theorem w089000 : w876072 := by
  intro p _ _ W h
  refine ⟨fun x y => w058570.w648701 _ h x y, fun n x hu hd hx => ?_⟩
  have w403448 := w322504.w391645 _ (W.w610832 h Unit) n.w224517 hx
  change w560912.w746031 (h • n.up) (h • n.w807418) (h • x) at w403448
  rwa [hu, hd] at w403448

end w439130.w906888.w565755.v084879
