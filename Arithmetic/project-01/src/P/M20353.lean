import P.M92620

open scoped ENNReal
noncomputable section
namespace w439130.w906888.v602443.w961244
open w357961 w439130.w906888

namespace w914694

private theorem w307412 {T : v556251} {B S' : T.Sub Unit} (le : S' ≤ B) (W : T.Sub Unit) :
    T.rel B W = T.rel B (S' ⊔ W) + T.rel S' W := by
  rw [← T.w899563 B, T.rel_add (le_sup_right : W ≤ S' ⊔ W) (sup_le_sup_right le _), T.w899563, sup_comm B,
    T.w513545 le_sup_right]

private theorem w375209 {T : v556251} {B S S' W : T.Sub Unit} (le : S' ≤ B) {c x y : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y)
    (hB : T.rel B W = ENNReal.ofReal (c * x)) (hS' : T.rel S' W = ENNReal.ofReal (c * y)) :
    ENNReal.ofReal (c * (x - y)) ≤ T.rel S (S' ⊔ W) + T.rel B (S ⊔ S') := by
  have split := w307412 le W
  rw [hB, hS'] at split
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hc hy), split, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  have zero : T.rel S' (S' ⊔ W) = 0 := T.w644840 le_sup_left
  simpa only [zero, add_zero] using w927660.w859709 B S S' (S' ⊔ W)

end w914694

open w914694 in
theorem w538727 (h : w497794) : w914694 := by
  intro A ℓ a U U' ha hU hU'
  set T := (A.B.pl ℓ).T
  set W := A.B.op ℓ (Matrix.of fun _ _ : Unit => a) T.o
  set c : ℝ := (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F
  have hc : 0 ≤ c := by positivity
  have le : A.B.w199037 ℓ U' ≤ A.B.w199037 ℓ (U ⊔ U') := (A.B.w199037 ℓ).monotone le_sup_right
  have w550355 : A.B.w199037 ℓ U ≤ A.B.w199037 ℓ (U ⊔ U') := (A.B.w199037 ℓ).monotone le_sup_left
  have key := w375209 (S := A.B.w199037 ℓ U) le hc (w322504.w847496 U') (A.B.w455992 ℓ a (U ⊔ U') ha)
    (A.B.w455992 ℓ a U' ha)
  have w248586 : T.rel (A.B.w199037 ℓ (U ⊔ U')) (A.B.w199037 ℓ U ⊔ A.B.w199037 ℓ U') ≠ ∞ := (h A U U' hU hU').1 ℓ
  have w085961 : T.rel (A.B.w199037 ℓ U) (A.B.w199037 ℓ U' ⊔ W) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ ((T.w473026 w550355 _).trans (T.w895721 _ le_sup_right))
    exact (A.B.w455992 ℓ a (U ⊔ U') ha).trans_ne ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.2 ⟨w085961, w248586⟩),
    ENNReal.toReal_add w085961 w248586] at key
  rw [w919496.w759258, w322504.w230914, w322504.w230914]
  exact key

end w439130.w906888.v602443.w961244
