import P.M82316

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

private theorem w218099 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hM : w476863 L t) :
    ∀ s : Finset Ω, (∀ c ∈ s, c ≠ 0) → w181039 fun b : w267866 L t => ∀ c ∈ s, b.1 c = 1 := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; exact ⟨1, one_ne_zero, fun b _ c hc => by simp at hc⟩
  | @insert c s hcs ih =>
    intro h
    have h1 : w181039 fun b : w267866 L t => b.1 c = 1 := ⟨c, h c (Finset.mem_insert_self c s), fun b hb => hb⟩
    have h2 := ih fun d hd => h d (Finset.mem_insert_of_mem hd)
    obtain ⟨a, ha, hab⟩ := hM.both _ _ h1 h2
    refine ⟨a, ha, fun b hb d hd => ?_⟩
    rcases Finset.mem_insert.1 hd with rfl | hd
    · exact (hab b hb).1
    · exact (hab b hb).2 d hd

theorem w263882 : w118022 := by
  intro hA hG hS L Ω F _ _ _ _ _ _ t ht x B
  have hM := hA.mean L Ω t ht
  obtain ⟨a0, ha0, hab⟩ := w218099 hM ((B.offDiag.image fun π => π.2 - π.1) ∪ B.filter (· ≠ 0)) (by
    intro c hc
    rcases Finset.mem_union.1 hc with hc | hc
    · obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.1 hc
      exact sub_ne_zero.2 (Finset.mem_offDiag.1 hπ).2.2.symm
    · exact (Finset.mem_filter.1 hc).2)
  refine ⟨a0, ha0, fun b hb π hπ w => ?_⟩
  have w573381 := hS L Ω t ht b
  have w264725 := hab b hb
  obtain ⟨h1, h2, w713276⟩ := Finset.mem_offDiag.1 hπ
  have hc : π.2 - π.1 ≠ 0 := sub_ne_zero.2 (Ne.symm w713276)
  have hbc : b.1 (π.2 - π.1) = 1 := w264725 _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨π, hπ, rfl⟩))
  have hba : b.1 π.1 ≤ 1 := by
    by_cases h0 : π.1 = 0
    · simp [h0]
    · exact (w264725 _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, h0⟩))).le
  have hc' : algebraMap Ω F (π.2 - π.1) ≠ 0 := (_root_.map_ne_zero _).2 hc
  constructor
  · intro hw
    have := ((hG L Ω F b.1 w573381 w (w739387 x π.1 π.2)).2 hw).2.2.2 (π.2 - π.1) π.1 hbc hba
    have e : algebraMap Ω F (π.2 - π.1) * w739387 x π.1 π.2 + algebraMap Ω F π.1 = x := by
      simp only [w739387]
      field_simp
      ring
    rwa [e] at this
  · intro hw
    have := ((hG L Ω F b.1 w573381 w x).2 hw).2.2.2 (π.2 - π.1)⁻¹ (-π.1 / (π.2 - π.1))
      (by rw [map_inv₀, hbc, inv_one]) (by rw [map_div₀, Valuation.map_neg, hbc, div_one]; exact hba)
    have e : algebraMap Ω F (π.2 - π.1)⁻¹ * x + algebraMap Ω F (-π.1 / (π.2 - π.1)) = w739387 x π.1 π.2 := by
      simp only [w739387, map_inv₀, map_div₀, map_neg]
      field_simp
      ring
    rwa [e] at this

end w439130.w902588.w984841
