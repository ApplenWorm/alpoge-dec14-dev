import P.M32657
set_option autoImplicit false
open Polynomial

theorem w803620.w013702.w225675 : w803620.w876214 := by
  intro K L _ _ _ _ al g w586492
  have i := (al.1 g).isIntegral
  refine ⟨_, minpoly.natDegree_pos i, _, minpoly.coeff_zero_ne_zero i w586492, fun O a h => ?_⟩
  obtain ⟨U, e⟩ := w740347.w196953.J.w451013 (algebraMap K (AlgebraicClosure K)) O.valuation
  have s := IsAlgClosed.splits ((minpoly K g).map (algebraMap K (AlgebraicClosure K)))
  rw [← map_pow, ← e, Valuation.comap_apply, Valuation.comap_apply, ← coeff_map, s.coeff_zero_eq_prod_roots_of_monic ((minpoly.monic i).map _), map_mul, map_pow,
    Valuation.map_neg, map_one, one_pow, one_mul, map_multiset_prod, map_pow, map_pow, ← natDegree_map (algebraMap K (AlgebraicClosure K)), s.natDegree_eq_card_roots,
    ← Multiset.card_map U.valuation]
  refine Multiset.prod_le_pow_card _ _ (Multiset.forall_mem_map_iff.2 fun ρ m => ?_)
  obtain ⟨σ, rfl⟩ := (Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly (F := K) (AlgebraicClosure K) g).ge (mem_rootSet'.2 (mem_aroots'.1 m))
  have c : (U.comap (σ : L →+* _)).valuation.IsEquiv (U.valuation.comap (σ : L →+* _)) :=
    Valuation.isEquiv_iff_val_le_one.2 ((ValuationSubring.valuation_le_one_iff _ _).trans (U.valuation_le_one_iff _).symm)
  refine ((c _ _).1 (h _ (ValuationSubring.ext _ _ fun x => ?_))).trans_eq (congrArg _ (σ.commutes a))
  exact (iff_of_eq (congrArg (· ∈ U) (σ.commutes x))).trans ((U.valuation_le_one_iff _).symm.trans (e.le_one_iff_le_one.trans (O.valuation_le_one_iff _)))
