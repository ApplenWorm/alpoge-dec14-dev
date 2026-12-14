module

public import P.M97387
public import P.M82560
public import P.M95018
public import P.M76954
public import P.M04222
public import P.M02714
public import P.M30191

@[expose] public section

noncomputable section

namespace w920300.w196431.w712472

open w357961 w357961.w903466 w357961.w080701 w883580.Field w920300.w196431 w920300.w196431.v556251
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w537557 (h : Ext L) {y z : h.W.M.F} (hy : y.v463997 = 0) (hz : w106374 z) {J : Finset v642603}
    (w513829 : w518530 J) (hzJ : w964890 J z) :
    -(w225675 (w962033 y) * w225675 z) ≤ w530770 ((w590413 h).φ y) z :=
  w285117 h w513829 hzJ y

end w920300.w196431.w712472
