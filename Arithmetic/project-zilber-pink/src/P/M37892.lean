module
public import P.M97227
public import P.M17602
public import P.M50030

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w198344
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w130377 {K : Type} [Field K] (W : w058570 K) (B : w036615) : w560912.w880964 (B.top W) (B.v480196 W) := by
  show B.top W ⊞₂ B.v480196 W = 0
  rw [w661912]
  exact w352282.v431133 B

theorem w379002 {K : Type} [Field K] (W : w058570 K) (B : w036615) {y y' : W.M.F}
    (hy : w560912.w746031 (B.top W) (B.v480196 W) y) (hy' : w560912.w746031 (B.top W) (B.v480196 W) y') :
    w560912.w746031 (B.top W) (B.v480196 W) (y ⊞₂ y') :=
  (w130377 W B).w867545 hy hy'

end w883580.Field.v690086.w993584.w198344
