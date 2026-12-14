module
public import P.M22139

@[expose] public section

namespace w439130.V.w052580

open NumberField IntermediateField

private lemma w317579 {k : Type} [Field k] [NumberField k] {α : k}
    (hα : ℚ⟮α⟯ = ⊤) {q : ℚ} (hq : q ≠ 0) : ℚ⟮q • α⟯ = ⊤ := by
  refine top_le_iff.mp (hα ▸ adjoin_simple_le_iff.mpr ?_)
  have h : α = q⁻¹ • (q • α) := by rw [smul_smul, inv_mul_cancel₀ hq, one_smul]
  have hm : q⁻¹ • (q • α) ∈ ℚ⟮q • α⟯ := smul_mem _ (mem_adjoin_simple_self ℚ (q • α))
  rwa [← h] at hm

theorem w934060 : w125597 := by
  intro k _ _
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ k
  by_cases h0 : α = 0
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [h0, adjoin_zero] at hα
    change ℚ⟮(1 : k)⟯ = ⊤
    rw [adjoin_one, hα]
  · obtain ⟨y, hy, w877391⟩ := IsAlgebraic.exists_integral_multiple
      ((IsFractionRing.isAlgebraic_iff ℤ ℚ k).mpr (.of_finite ℚ α))
    refine ⟨⟨y • α, w877391⟩, ?_, ?_⟩
    · intro h
      have h' : y • α = 0 := congrArg (fun x : 𝓞 k => (x : k)) h
      exact (smul_eq_zero.mp h').elim hy h0
    · have e : (y • α : k) = (y : ℚ) • α := by rw [Int.cast_smul_eq_zsmul]
      change ℚ⟮y • α⟯ = ⊤
      rw [e]
      exact w317579 hα (Int.cast_ne_zero.mpr    hy)

end w439130.V.w052580

end
