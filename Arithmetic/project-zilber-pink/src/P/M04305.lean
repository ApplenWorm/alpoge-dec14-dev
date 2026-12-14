import Mathlib
import P.M62824
import P.M81519
import P.M91288
import P.M13907

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.C.w066518

open Polynomial WeierstrassCurve.Affine w733392.V.w953727

noncomputable section

variable {w131897 : Type} [Field w131897] [DecidableEq w131897]

theorem w718088 (l : w131897) (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] :
    V.w868153 l C = l * ∏ T ∈ (w713356 l C).toFinset, (l / w972207 T ^ 2) := by
  rw [V.w868153, finprod_mem_eq_finite_toFinset_prod _ (w713356 l C)]

theorem w549329 (l : w131897) (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] :
    w962158 l C = ∏ T ∈ (w713356 l C).toFinset, (X - Polynomial.C (w972207 T)) := by
  rw [w962158, finprod_mem_eq_finite_toFinset_prod _ (w713356 l C)]

theorem w885582 (l : w131897) (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] :
    (w962158 l C).coeff 0 = ∏ T ∈ (w713356 l C).toFinset, (-w972207 T) := by
  rw [coeff_zero_eq_eval_zero, w549329, eval_prod]
  simp

theorem w566920 (l : w131897) (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C] :
    V.w868153 l C = l * (l ^ (w713356 l C).toFinset.card / ((w962158 l C).coeff 0) ^ 2) := by
  rw [w718088, w885582, ← Finset.prod_pow, ← Finset.prod_const, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun T _ => ?_
  rw [neg_sq]

omit [DecidableEq w131897] in
theorem w058639 {ι : Type} (w : AddValuation w131897 (WithTop ℤ)) (s : Finset ι) (g : ι → w131897) :
    w (∏ i ∈ s, g i) = ∑ i ∈ s, w (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, AddValuation.map_mul, ih]

end

end w733392.C.w066518

namespace w733392.C

open Polynomial w733392.V.w953727 w733392.C.w066518

theorem w097859 : w395851 := by
  intro w131897 _ _ _ l _ _ C _ _ K0 hl w734129
  rw [w566920]
  exact K0.mul_mem hl (K0.div_mem (K0.pow_mem hl _) (K0.pow_mem (w734129 0) _))

theorem w665541 : w489925 := by
  intro w131897 _ _ _ w l _ _ C _ hx
  rw [w718088, v323729, AddValuation.map_mul, w058639]
  have key : ∀ T ∈ (w713356 l C).toFinset, w (l / w972207 T ^ 2) = w l := by
    intro T hT
    have h0 : w (w972207 T) = 0 := hx T (by simpa using hT)
    rw [AddValuation.map_div, AddValuation.map_pow, h0, smul_zero, sub_zero]
  rw [Finset.sum_congr rfl key, Finset.sum_const, add_smul, one_smul, add_comm]

end w733392.C
