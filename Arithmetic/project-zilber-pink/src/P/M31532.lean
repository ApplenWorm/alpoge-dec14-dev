module
public import P.M52273
public import P.M90161

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L}

open Classical in
def w584145 (Ps : Finset (v921748 L)) (x : v921748 L → h.W.M.F) : h.v001272 where
  supp := Ps
  n := fun p => (h.v485645 p).v885041 (if p ∈ Ps then x p else 0)
  w907786 := fun p => ((h.v485645 p).w453492 _ 0).2.1

theorem w137198 (Ps : Finset (v921748 L)) (x : v921748 L → h.W.M.F) : (w584145 Ps x).supp = Ps := rfl

theorem w768452 {Ps : Finset (v921748 L)} (x : v921748 L → h.W.M.F) {p : v921748 L} (hp : p ∈ Ps) :
    (w584145 Ps x).n p = (h.v485645 p).v885041 (x p) := by
  simp [w584145, hp]

theorem w227355 {Ps : Finset (v921748 L)} (x : v921748 L → h.W.M.F) (M : v921748 L → ℝ)
    (hM : ∀ p ∈ Ps, w225675 (x p).w219048 ≤ M p) : h.w606687 (w584145 Ps x) ≤ ∑ p ∈ Ps, h.w866283 p * M p := by
  unfold v166225.w606687
  rw [w137198]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [w768452 x hp, (h.v485645 p).w128974]
  refine mul_le_mul_of_nonneg_left (hM p hp) (div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _))
  exact_mod_cast (p.1.P).2.one_lt.le

end w883580.Field.v690086
