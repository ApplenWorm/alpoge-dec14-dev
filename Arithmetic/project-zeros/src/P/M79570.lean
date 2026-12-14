module

public import P.M85788
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M22305
public import P.M35644
public import P.M69934
public import P.M44585

@[expose] public section

noncomputable section
namespace w920300.w296662.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w920300.w296662
open w357961.w080701 (w630197)

theorem w089000 : w876072 := by
  intro p _ _ W h
  refine ⟨fun x y => w058570.w648701 _ h x y, fun n x hu hd hx => ?_⟩
  have w403448 := w322504.w391645 _ (W.w610832 h Unit) n.w224517 hx
  change w560912.w746031 (h • n.up) (h • n.w807418) (h • x) at w403448
  rwa [hu, hd] at w403448

end w920300.w296662.w565755.v084879
