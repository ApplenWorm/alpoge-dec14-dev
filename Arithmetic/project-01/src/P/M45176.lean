import P.M89221
set_option autoImplicit false

open Polynomial IntermediateField

namespace w341306

theorem w191870 : v212767 → v775441 → v745445 → v226618 → w097548 := by
  classical
  intro hull w281695 con w403806 k _ _ w942729 Ω _ _ _ T r hT
  have : CharZero k := (algebraMap k ℂ).charZero
  have : CharZero (RatFunc k) := charZero_of_injective_algebraMap (algebraMap k (RatFunc k)).injective
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (RatFunc k)
  let _ : Algebra k Ω := ((algebraMap (RatFunc k) Ω).comp (algebraMap k (RatFunc k))).toAlgebra
  have : IsScalarTower k (RatFunc k) Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have int : ∀ y : Ω, IsIntegral (RatFunc k) y := fun y => (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  obtain ⟨s, s1, s2⟩ := w281695 k Ω T r hT
  obtain ⟨T', t1, t2⟩ := con k Ω T hT
  obtain ⟨k', fin, hk⟩ := w942729 (algebraicClosure k Ω) T' (r.factorial * ∏ y ∈ s, (minpoly (RatFunc k) y).natDegree.factorial) t1
  let f : k' →ₐ[k] Ω := (algebraicClosure k Ω).val.comp k'.val
  have fs : Finite ↥((s : Set Ω) ∪ Set.range fun i => f (Module.finBasis k k' i)) := (s.finite_toSet.union (Set.finite_range _)).to_subtype
  refine ⟨adjoin (RatFunc k) ((s : Set Ω) ∪ Set.range fun i => f (Module.finBasis k k' i)), finiteDimensional_adjoin fun y _ => int y, fun y hr hy => ?_⟩
  obtain ⟨M, e, _, -, rk, un, -⟩ := hull (RatFunc k) Ω T (insert y s) (Finset.forall_mem_insert _ _ _ |>.2 ⟨hy, s1⟩)
  have mem : ∀ z ∈ insert y s, z ∈ M := fun z hz => e.ge (subset_adjoin _ _ (Set.mem_biUnion (Finset.mem_coe.2 hz) (mem_rootSet.2 ⟨minpoly.ne_zero (int z), minpoly.aeval _ z⟩)))
  have w449075 : Module.finrank (RatFunc k) M ≤ r.factorial * ∏ y ∈ s, (minpoly (RatFunc k) y).natDegree.factorial := by
    refine rk.trans ?_
    by_cases h : y ∈ s
    · rw [Finset.insert_eq_of_mem h]
      exact Nat.le_mul_of_pos_left _ r.factorial_pos
    · rw [Finset.prod_insert h]
      exact Nat.mul_le_mul_right _ (Nat.factorial_le hr)
  refine sup_le (adjoin.mono _ _ _ Set.subset_union_left) (adjoin_le_iff.2 fun c hc => ?_)
    (w403806 k (RatFunc k) Ω _ M y (adjoin_le_iff.2 fun z hz => mem z (Finset.mem_insert_of_mem hz)) (mem y (Finset.mem_insert_self _ _)) (s2 y hr hy))
  obtain ⟨h1, h2⟩ := t2 ⟨c, mem_algebraicClosure_iff.2 hc.1⟩
  have h3 := hk _ (h2.trans_le (((congrArg natDegree (M.minpoly_eq ⟨c, hc.2⟩)).ge.trans (minpoly.natDegree_le _)).trans w449075)) (h1 (un c hc.2))
  have h4 : c = f ⟨_, h3⟩ := rfl
  rw [h4, ← (Module.finBasis k k').sum_repr ⟨_, h3⟩, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_smul, ← algebraMap_smul (RatFunc k)]
  exact IntermediateField.smul_mem _ (subset_adjoin _ _ (.inr ⟨i, rfl⟩))

end w341306
