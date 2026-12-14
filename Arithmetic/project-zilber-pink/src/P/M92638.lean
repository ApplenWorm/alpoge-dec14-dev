import Mathlib
import P.M33870
import P.M00242

namespace v648205

namespace w838313

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma w553583 (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    w527396 (a * b) = w527396 a * w527396 b := by
  unfold w527396
  rcases lt_or_gt_of_ne ha with h | h <;> rcases lt_or_gt_of_ne hb with h' | h'
  · have hab : 0 < a * b := mul_pos_of_neg_of_neg h h'
    simp [hab, not_lt.mpr h.le, not_lt.mpr h'.le]
  · have hab : a * b < 0 := mul_neg_of_neg_of_pos h h'
    simp [not_lt.mpr hab.le, not_lt.mpr h.le, h']
  · have hab : a * b < 0 := mul_neg_of_pos_of_neg h h'
    simp [not_lt.mpr hab.le, not_lt.mpr h'.le, h]
  · have hab : 0 < a * b := mul_pos h h'
    simp [hab, h, h']

private lemma w490156 (r : ℝ) : w527396 r * w527396 r = 1 := by
  unfold w527396
  split_ifs <;> norm_num

private lemma w632943 (r : ℝ) : ‖w527396 r‖ = 1 := by
  unfold w527396
  split_ifs <;> simp

theorem w267353 (A : Finset {v : InfinitePlace K // v.IsReal}) {x y : K} (hx : x ≠ 0)
    (hy : y ≠ 0) : w194233 A (x * y) = w194233 A x * w194233 A y := by
  unfold w194233
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [map_mul]
  exact w553583 _ _ ((map_ne_zero _).mpr hx) ((map_ne_zero _).mpr hy)

theorem w332677 (A : Finset {v : InfinitePlace K // v.IsReal}) {x : K} (hx : x ≠ 0) :
    w194233 A x * w194233 A x = 1 := by
  unfold w194233
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun v _ => w490156 _

theorem w164945 (A : Finset {v : InfinitePlace K // v.IsReal}) {x : K} (hx : x ≠ 0) :
    ‖w194233 A x‖ = 1 := by
  unfold w194233
  rw [norm_prod]
  exact Finset.prod_eq_one fun v _ => w632943 _

theorem w157133 (x : K) : w194233 (∅ : Finset {v : InfinitePlace K // v.IsReal}) x = 1 := by
  simp [w194233]

end w838313

end v648205
