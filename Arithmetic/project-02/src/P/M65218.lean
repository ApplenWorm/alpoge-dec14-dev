import P.M14858

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

theorem w366337 : w916980 := by
  intro L V _ _ _ e ζ T W h
  have := h.fin
  have e0 := h.pos.ne'
  have : NeZero e := ⟨e0⟩
  have eL : (e : L) ≠ 0 := h.prim.neZero'.out
  have sup : ⨆ j ∈ range e, W ⊓ T.eigenspace (ζ ^ j) = W := by
    refine le_antisymm (iSup₂_le fun _ _ => inf_le_left) fun v w573381 => ?_
    have z := h.prim.inv
    have e1 : ∑ j ∈ range e, ∑ m ∈ range e, ((ζ⁻¹ ^ m) ^ j / e) • (T ^ m) v = v := by
      rw [sum_comm, sum_eq_single_of_mem 0 (mem_range.2 h.pos) fun m hm h0 => ?_] <;> rw [← sum_smul, ← sum_div]
      · simp [eL]
      · rw [geom_sum_eq (z.pow_ne_one_of_pos_of_lt h0 (mem_range.1 hm)), pow_right_comm, z.pow_eq_one]
        simp
    rw [← e1]
    refine sum_mem fun j hj => Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj ⟨sum_mem fun m _ =>
      W.smul_mem _ (End.pow_apply_mem_of_forall_mem m h.map v w573381), End.mem_eigenspace_iff.2 ?_⟩)
    have h1 := (sum_range_succ' (fun m => ((ζ⁻¹ ^ m) ^ j / e) • (T ^ m) v) e).symm.trans (sum_range_succ _ e)
    rw [z.pow_eq_one, h.pow v w573381, pow_zero, pow_zero, End.one_apply, add_left_inj] at h1
    rw [map_sum, ← h1, smul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [map_smul, smul_smul, pow_succ' T, End.mul_apply, pow_succ', mul_pow, ← mul_div_assoc, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ (h.prim.ne_zero e0), one_pow, one_mul]
  have tot : ∑ j ∈ range e, v490912 ζ T W j = finrank L W := by
    have ind : iSupIndep fun j : Fin e => W ⊓ T.eigenspace (ζ ^ j.1) :=
      (T.eigenspaces_iSupIndep.comp fun i j k => Fin.ext (h.prim.pow_inj i.2 j.2 k)).mono fun _ => inf_le_right
    have h1 := LinearMap.finrank_range_of_inj ind.dfinsupp_lsum_injective
    rw [← Submodule.iSup_eq_range_dfinsupp_lsum, show finrank L (Π₀ _, _) = _ from finrank_directSum L _] at h1
    rw [sum_range]
    refine h1.symm.trans (congrArg (fun U : Submodule L V => finrank L U) (Eq.trans ?_ sup))
    exact le_antisymm (iSup_le fun j => le_iSup₂_of_le j.1 (mem_range.2 j.2) le_rfl)
      (iSup₂_le fun j hj => le_iSup_of_le ⟨j, mem_range.1 hj⟩ le_rfl)
  refine ⟨tot, sup, fun ι _ v k li w573381 hk => ?_⟩
  have le : ∀ j, (univ.filter fun i => k i % e = j).card ≤ v490912 ζ T W j := fun j => by
    rw [← Fintype.card_subtype]
    have mem : ∀ i : {i // k i % e = j}, v i ∈ W ⊓ T.eigenspace (ζ ^ j) := fun i =>
      ⟨w573381 i, End.mem_eigenspace_iff.2 (by rw [hk, pow_eq_pow_mod _ h.prim.pow_eq_one, i.2])⟩
    rw [← finrank_span_eq_card (li.comp (fun i : {i // k i % e = j} => i.1) Subtype.val_injective)]
    exact Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 mem))
  have fib : ∀ f : ℕ → ℝ, ∑ i, f (k i % e) = ∑ j ∈ range e, (univ.filter fun i => k i % e = j).card * f j := fun f => by
    rw [← sum_fiberwise_of_maps_to (t := range e) (g := fun i => k i % e) fun i _ => mem_range.2 (Nat.mod_lt _ h.pos)]
    exact sum_congr rfl fun j _ => by
      rw [sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], sum_const, nsmul_eq_mul]
  rw [fib fun j => (j : ℝ) / e]
  refine ⟨sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le j)) (by positivity), fun sp => ?_⟩
  have eq := (sum_eq_sum_iff_of_le (s := range e) fun j _ => le j).1 (by
    rw [tot, ← sp, finrank_span_eq_card li]
    exact (card_eq_sum_card_fiberwise fun i _ => mem_range.2 (Nat.mod_lt _ h.pos)).symm)
  refine ⟨sum_congr rfl fun j hj => by rw [eq j hj], ?_⟩
  rw [card_filter, Nat.cast_sum, fib fun j => ((if j ≠ 0 then 1 else 0 : ℕ) : ℝ), range_eq_Ico,
    sum_eq_sum_Ico_succ_bot h.pos, if_neg (not_not.2 rfl), Nat.cast_zero, mul_zero, zero_add]
  exact sum_congr rfl fun j hj => by
    rw [eq j (mem_range.2 (mem_Ico.1 hj).2), if_pos (Nat.ne_of_gt (mem_Ico.1 hj).1), Nat.cast_one, mul_one]

end w439130.w902588.w526801
