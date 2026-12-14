module
public import P.M25131

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.w832911
open w357961 w903466 v767560 w080701

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

def w344779 (ν : h.v001272) (s : Finset (v921748 L)) (u : ∀ p : v921748 L, (h.A.res p.1.P).M.F) (S : h.W.M.Sub Unit) : ℝ :=
  h.w445346 S + ∑ p ∈ ν.supp, h.w866283 p * (h.v485645 p).T.w605439 ((h.v485645 p).w199037 S) (ν.n p).pt.1 +
    ∑ p ∈ s, h.w866283 p * w530770 (w560912.v777704 ((h.res p).red S)) (u p)

end w883580.Field.w832911
