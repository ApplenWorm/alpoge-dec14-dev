import P.M27608
import P.M22096
import P.M75429

set_option autoImplicit false
noncomputable section
namespace w056784.C.w264051
open w810138 Matrix Complex
open w810138.w468798 (w179415)
open w299695.P (w217210 w337609)
open w228282 (v918804 w476996)
variable {g r : ℕ}

theorem term {T : w300491 (g + r)} (h : T.IsSymm) {u a b : w217210 (g + r)} {x y y' : w217210 g} {m : w217210 r}
    (hx : ∀ i, u (Fin.castAdd r i) = x i) (hm : ∀ j, u (Fin.natAdd g j) = m j) (ha : ∀ i, a (Fin.castAdd r i) = -y' i)
    (hb : ∀ i, b (Fin.castAdd r i) = y i) (h0 : ∀ j, b (Fin.natAdd g j) = 0) :
    ex (u ⬝ᵥ T *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2) = ex (m ⬝ᵥ w821038 T *ᵥ m / 2) *
      (w337609 ((2 * Real.pi * I) • w476996 T *ᵥ m) x * ex (x ⬝ᵥ v918804 T *ᵥ x / 2 + x ⬝ᵥ y + y' ⬝ᵥ y / 2)) := by
  have : ∑ j, m j * ∑ i, T (Fin.natAdd g j) (Fin.castAdd r i) * x i =
      ∑ i, x i * ∑ j, T (Fin.castAdd r i) (Fin.natAdd g j) * m j := by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h.apply]; ring
  simp only [w337609, ex, ← exp_add, dotProduct_smul, smul_eq_mul]
  congr 1
  simp only [dotProduct, mulVec, Fin.sum_univ_add, hx, hm, ha, hb, h0, mul_add, Finset.sum_add_distrib, this, v918804, w476996, w821038,
    submatrix_apply, mul_zero, Finset.sum_const_zero, neg_mul, Finset.sum_neg_distrib]
  ring

theorem coe : w264051 := by
  intro g r M T k h
  rw [w299695.P.M.w877482, ← tsum_mul_left, w299695.P.w809892 (show (v918804 T)ᵀ = v918804 T from h.submatrix _), w228282.co, w228282.v956908]
  refine tsum_congr fun n => ?_
  dsimp only [w179415]
  refine term h (fun i => ?_) (fun j => ?_) (fun i => ?_) (fun i => ?_) fun j => ?_
  · simp [sub_eq_add_neg]
  · rcases k with ⟨_ | p, c⟩
    · simp [v481252]
    · simp only [v481252, Sum.elim_inr, Fin.addCases_right, Option.elim]
      split_ifs <;> simp
  all_goals simp

end w056784.C.w264051
