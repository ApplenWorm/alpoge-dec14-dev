module

public import P.M83083

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w262893
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : w541013 L}

def w873665 (F : E.w168529) (j : Fin F.S.r) : w131897 → w778835 E.w.D (F.S.N j) :=
  fun ω => F.X.X' j ω - v349236.w785909.w249855 (F.S.N j) (F.X.U ω j)

def w536291 (F : E.w168529) : E.w.W.M.F :=
  w381257 Finset.univ fun j : Fin F.S.r => (F.σ j).toNNReal • w851296 E.w.W (w873665 F j)

def w311291 (F : E.w168529) : E.w.W.M.F :=
  w381257 Finset.univ fun j : Fin F.S.r => (F.σ j).toNNReal • w851296 E.w.W (fun ω => F.X.U ω j)

def w425992 (F : E.w168529) : E.w.W.M.F :=
  E.A • E.w158919 (fun j : Fin F.S.r => F.e j) (fun _ => F.S.w245590) (fun j ω => F.X.U ω j)

end w920300.w541013.w262893

end
