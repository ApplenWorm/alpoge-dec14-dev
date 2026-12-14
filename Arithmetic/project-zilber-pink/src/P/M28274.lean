module
public import P.M42796
public import P.M17602
public import P.M62551
public import P.M50030
public import P.M51880

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w979953 (B : w036615) : w560912.w880964 (B.top h.W) (B.v480196 h.W) :=
  w036615.w224517 (W := h.W) B

theorem w392941 (B : w036615) {y : h.W.M.F} (hy : B.w662836 y) : w560912.w746031 (B.top h.W) (B.v480196 h.W) y := by
  haveI := h.toExt.w175832
  exact ((w979953 h B).w083920).2 (w352282.w044284 (W := h.W) hy)

theorem w708877 (B : w036615) {y : h.W.M.F} (hy : w521195 y) (hoff : B.w932892 h.W y) :
    w560912.w746031 (B.top h.W) (B.v480196 h.W) y ∧ w530770 (B.top h.W) y = 0 ∧ w530770 (B.v480196 h.W) y = 0 := by
  haveI := h.toExt.w175832
  exact w838467 (w979953 h B) ⟨(w036615.w252960 (W := h.W) B).1, (w036615.w208856 (W := h.W) B).1⟩
    ⟨(w036615.w252960 (W := h.W) B).2, (w036615.w208856 (W := h.W) B).2⟩ hoff

theorem w342815 (B : w036615) {y y' : h.W.M.F} (hy : w560912.w746031 (B.top h.W) (B.v480196 h.W) y)
    (hy' : w560912.w746031 (B.top h.W) (B.v480196 h.W) y') : w560912.w746031 (B.top h.W) (B.v480196 h.W) (y ⊞₂ y') :=
  (w979953 h B).w867545 hy hy'

theorem w428151 (B : w036615) {c : ℝ≥0} (hc : c ≠ 0) {y : h.W.M.F}
    (hy : w560912.w746031 (B.top h.W) (B.v480196 h.W) y) :
    w560912.w880964 (c • B.top h.W) (c • B.v480196 h.W) ∧ w560912.w746031 (c • B.top h.W) (c • B.v480196 h.W) y :=
  ⟨(w979953 h B).smul c, (w979953 h B).w305559 hy c⟩

end w883580.Field.v690086.w993584
