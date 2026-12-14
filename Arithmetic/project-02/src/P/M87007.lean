import P.M26430

namespace w439130.w902588

open IntermediateField

theorem w987645 : w539226 := by
  intro c hR L Ω _ _ _ t hb N b
  obtain ⟨w539097, π, -, -, w472461⟩ := hR L Ω t hb N
  have hmem : ∀ a ∈ L⟮t⟯, a ∈ N.1 := fun a ha => N.1.algebraMap_mem ⟨a, ha⟩
  have w187204 : t ∈ N.1 := hmem t (mem_adjoin_simple_self L t)
  have hu0 : 0 ≤ b.v791575 N := Real.sInf_nonneg fun x hx => hx.1.le
  have hpos : 0 < b.v791575 N := by
    refine lt_of_le_of_ne hu0 fun h0 => ?_
    have hz : ∀ a ∈ N.1, w553964 (b.1 a) = 0 := fun a ha => by
      rw [show a = ((⟨a, ha⟩ : N.1) : Ω) from rfl, w472461 b ⟨a, ha⟩, ← h0, mul_zero]
    rcases b.2.2 with h | ⟨c', hc'⟩
    · rw [hz t w187204] at h; norm_num at h
    · have hm : t - algebraMap L Ω c' ∈ N.1 := by
        refine N.1.sub_mem w187204 (hmem _ ?_)
        exact IntermediateField.algebraMap_mem L⟮t⟯ c'
      rw [hz _ hm] at hc'; norm_num at hc'
  refine ⟨hpos, ?_, fun a ha => ⟨(π b).v121985 ⟨a, ha⟩, w472461 b ⟨a, ha⟩⟩⟩
  have := w539097
  obtain ⟨z, hz⟩ := c.w477299 L N.1 (π b)
  refine ⟨z, z.2, ?_⟩
  rw [w472461 b z, hz]
  simp

end w439130.w902588
