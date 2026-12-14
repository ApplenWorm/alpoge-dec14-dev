module
public import P.M53833
public import P.M13355
public import Mathlib.Analysis.AbsoluteValue.Equivalence

noncomputable section
namespace w439130.w611278.w561494
open Dual
open scoped NNReal ENNReal
open Module

private def v520292 {F : Type} [Field F] (v : Valuation F ℝ≥0) : AbsoluteValue F ℝ where
  toFun x := v x
  map_mul' x y := by simp
  nonneg' x := (v x).2
  eq_zero' x := by simp
  add_le' x y := by exact_mod_cast v.map_add_le le_self_add le_add_self

public theorem w783514 : w941282 := by
  classical
  intro _ E F _ _ _ _ u
  by_contra inf
  let v := fun i : Fin (finrank E F + 1) => (Set.Infinite.diff inf (Set.finite_singleton 1)).natEmbedding _ i
  have ext : ∀ i c, (v i).1 (algebraMap E F c) = u c := fun i => DFunLike.congr_fun (v i).2.1
  choose a h₁ h₂ using AbsoluteValue.exists_one_lt_lt_one_pi_of_not_isEquiv (v := fun i => v520292 (v i).1)
    (fun i => by_contra fun k => (v i).2.2 (Valuation.ext fun x => by
      obtain rfl | x₀ := eq_or_ne x 0
      · simp
      · rw [Valuation.one_apply_of_ne_zero x₀]
        exact NNReal.coe_injective (AbsoluteValue.not_isNontrivial_apply k x₀)))
    fun i j ne k => ne (Fin.val_injective (Function.Embedding.injective _ (Subtype.ext
      (w361027.w937010 (K := E) k fun c => (ext i c).trans (ext j c).symm))))
  have li : LinearIndependent E a := Fintype.linearIndependent_iff.2 fun c hc => by
    obtain ⟨i, max⟩ := Finite.exists_max fun i => u (c i)
    suffices u (c i) = 0 from fun j => (map_eq_zero u).1 (le_antisymm (this ▸ max j) zero_le)
    by_contra c₀
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_eq_zero_iff_eq_neg] at hc
    have le : (v i).1 (c i • a i) ≤ u (c i) := by
      rw [hc, Valuation.map_neg]
      refine Valuation.map_sum_le _ fun j hj => ?_
      rw [Algebra.smul_def, map_mul, ext]
      exact (mul_le_of_le_one_right' (show (v i).1 (a j) ≤ 1 from (h₂ j i (Finset.ne_of_mem_erase hj).symm).le)).trans (max j)
    rw [Algebra.smul_def, map_mul, ext] at le
    exact (lt_mul_of_one_lt_right (pos_iff_ne_zero.2 c₀) (h₁ i)).not_ge le
  simpa using li.fintype_card_le_finrank

end w439130.w611278.w561494
