import P.M25476

noncomputable section

namespace w439130.w691679

open w439130.w633140

namespace w700233

theorem w239590 {L K : Type} [Field L] [Field K] [Algebra L K] {p : ℕ} {ω} {f : K}
    {O : ValuationSubring K} (h : w119994 (L := L) (p := p) O (v532100 0 ω f)) : f ∈ O := by
  obtain ⟨t, c, y, hc, he⟩ := h
  have w681963 := congrArg (PiTensorProduct.isEmptyEquiv (Fin 0)) he
  simp only [v532100, map_sum, map_smul, PiTensorProduct.isEmptyEquiv_apply_tprod, smul_eq_mul,
    mul_one, Fin.prod_univ_zero, div_one] at w681963
  rw [w681963]
  exact sum_mem fun a _ => hc a

theorem w617278 {L K : Type} [Field L] [Field K] [Algebra L K]
    (R : Subring K) (hR : R ≤ (algebraMap L K).range) {f : K} (hf : IsIntegral R f) :
    IsAlgebraic L f := by
  let e : L ≃+* (algebraMap L K).range := RingEquiv.ofBijective (algebraMap L K).rangeRestrict
    ⟨fun a b hab => (algebraMap L K).injective (congrArg Subtype.val hab),
      (algebraMap L K).rangeRestrict_surjective⟩
  have hcomp : (algebraMap L K).comp (e.symm.toRingHom.comp (Subring.inclusion hR)) =
      (RingHom.id K).comp (algebraMap R K) := by
    ext x
    have := congrArg Subtype.val (e.apply_symm_apply (Subring.inclusion hR x))
    exact this
  exact (IsIntegral.map_of_comp_eq _ _ hcomp hf).isAlgebraic

end w700233

theorem w700233 : w993777 := by
  intro L K _ _ _ p ω f h
  have hmem : f ∈ (⨅ V : {V : ValuationSubring K //
      ((algebraMap L K).range : Set K) ⊆ V.toSubring}, V.1.toSubring) := by
    rw [Subring.mem_iInf]
    rintro ⟨V, hV⟩
    exact w700233.w239590 (h V fun a => hV ⟨a, rfl⟩)
  rw [iInf_valuationSubring_superset] at hmem
  exact w700233.w617278 _ (Subring.closure_le.2 le_rfl) hmem

end w439130.w691679
