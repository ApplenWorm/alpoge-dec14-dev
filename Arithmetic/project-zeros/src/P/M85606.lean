module

public import P.M86898
public import P.M19620
public import P.M27479
public import P.M61185

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w346616.w732033.w289769
open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem w363842 {x : h.W.M.F} (hx : w521195 x) : x.v463997 = 0 := by
  have hc : w610132 ((0 : h.W.M.F).v933416 1) := fun g => by
    rw [w058570.v050755, w058570.w136304, ← w058570.v050755, w834850]
  have e := w560912.w744319 x 0 1
  have e0 := (h.w999140 _).1 hx _ hc
  rw [w087532] at e
  linarith

theorem w092284 {x : h.W.M.F} (hx : x.v463997 = 0) (y : h.W.M.F) : w530770 x.w219048 y.w219048 = w530770 x y := by
  have hm := w883580.Field.w553956.w136977 h
  rw [w883580.Field.w832911.w257681.w932200 hm, w883580.Field.w832911.w257681.w863117 hm, hx, zero_mul, sub_zero]

end w920300.w541013.w346616.w732033.w289769

end
