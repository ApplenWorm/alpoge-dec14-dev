module

public import P.M85788
public import P.M65132
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M44585
public import P.M96269
public import P.M60539
public import P.M25209
public import P.M88747
public import P.M71103
public import P.M18542
public import P.M75316
public import P.M58294

@[expose] public section

open scoped NNReal
noncomputable section
namespace w920300.w296662.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w920300.w296662
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

namespace w115611
open w080701
variable {K : Type} [Field K] {W : w058570 K} [W.IsDense]

private theorem w430833 {I : Finset v642603} {x x' : W.M.F} (h : w560912.w880964 x x') (hx : w964890 I x)
    (hx' : w964890 I x') {U : W.M.Sub Unit} (hU : U ∈ w516530 W I) : w560912.w911999 x x' U := by
  obtain ⟨I', hd, hU⟩ := hU
  have indep : ∀ {y : W.M.F}, w964890 I y → ∀ a, w322504.w553964 (U ⊓ y.step a) = w322504.w553964 U * w322504.w553964 (y.step a) := fun hy a => by
    have := w849817 hU (hy.v187697 hd.symm a)
    rwa [v747052.Sub.w972527, inf_comm, mul_comm] at this
  rw [w560912.w911999, w338052 (indep hx), w338052 (indep hx'), h.v463997]
  ring

private theorem w560012 {I : Finset v642603} {x x' : W.M.F} (h : w560912.w880964 x x') (hx : w964890 I x)
    (hx' : w964890 I x') {S : W.M.Sub Unit} (hS : w788341 W I S) : w560912.w911999 x x' S := by
  have shift : ∀ {U : W.M.Sub Unit},
      w560912.w911999 x x' U ↔ w560912.w911999 (x.v933416 (-x.v463997)) (x'.v933416 (-(-x.v463997))) U := fun {U} => by
    rw [w560912.w911999, w560912.w911999, w560912.w744319, w560912.w744319]
    constructor <;> intro e <;> linarith
  have mass : v296260 (W.M.Sub Unit) = 1 := W.mass
  refine shift.2 (w322504.w092001 (h.v933416 _) ?_ (fun U hU => shift.1 (w430833 h hx hx' hU)) hS)
  rw [w560912.w669734, mass]
  ring

end w115611

theorem w013211 : w115611 := by
  intro p _ _ W _ D S U lam m _ _ ok ι Ω κ X φ hφ hζ i y n hy up w807418
  refine hy W.M φ hφ n fun N hN => ?_
  rw [hζ N hN.w207211]
  obtain ⟨d, on⟩ := S.w536340 ok hN
  exact fun t => w115611.w560012 n.w224517 up w807418 (on.v187697 w606729 t)

end w920300.w296662.w565755.v084879
