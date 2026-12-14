import P.M20203
import P.M49711
import P.M32220

namespace w439130.w902588.v349236

open Module
open scoped NNReal Classical

theorem w475879 : w314874 := by
  intro G hS hG hD hV hL w739702 L Ω F _ _ _ _ _ _ t hB X b S M hM
  have g := fun i => (hG L Ω F t hB X b).2 S _ hM.tow398337 i
  refine ⟨hM.tow398337, fun i => (g i).2.1, fun i => (G.w290733 L Ω F t hB b _ _ (g i).1).2.1,
    fun β => (hV L Ω F t hB X b S M hM β).1, fun β => (hV L Ω F t hB X b S M hM β).2, hL L Ω F t hB X b S M hM,
    hM.slope, hM.par, hM.centre, ?_, hD L Ω F t hB X b S M hM⟩
  have h : ∑ i, S.d i = 2 * w236986 Ω F - 2 := w739702 L Ω F t hB X b S M hM
  simp only [(hS L S).1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, S.v659030,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  unfold w753444.n
  omega

end w439130.w902588.v349236
