import P.M26430

namespace w439130.w902588

open IntermediateField

theorem w915798 : w265860 := by
  intro c hR L Ω _ _ _ t hb b a ha
  have hfin : FiniteDimensional L⟮t⟯ (IntermediateField.adjoin L⟮t⟯ {a}) :=
    IntermediateField.adjoin.finiteDimensional (hb.alg.isAlgebraic a).isIntegral
  let N : v752461 L t := ⟨IntermediateField.adjoin L⟮t⟯ {a}, hfin⟩
  obtain ⟨w539097, π, -, -, w472461⟩ := hR L Ω t hb N
  have hmem : ∀ x ∈ L⟮t⟯, x ∈ N.1 := fun x hx => N.1.algebraMap_mem ⟨x, hx⟩
  have w187204 : t ∈ N.1 := hmem t (mem_adjoin_simple_self L t)
  have hu0 : 0 ≤ b.v791575 N := Real.sInf_nonneg fun x hx => hx.1.le
  have hpos : 0 < b.v791575 N := by
    refine lt_of_le_of_ne hu0 fun h0 => ?_
    have hz : ∀ x ∈ N.1, w553964 (b.1 x) = 0 := fun x hx => by
      rw [show x = ((⟨x, hx⟩ : N.1) : Ω) from rfl, w472461 b ⟨x, hx⟩, ← h0, mul_zero]
    rcases b.2.2 with h | ⟨c', hc'⟩
    · rw [hz t w187204] at h; norm_num at h
    · have hm : t - algebraMap L Ω c' ∈ N.1 :=
        N.1.sub_mem w187204 (hmem _ (IntermediateField.algebraMap_mem L⟮t⟯ c'))
      rw [hz _ hm] at hc'; norm_num at hc'
  have := w539097
  let a' : N.1 := ⟨a, IntermediateField.mem_adjoin_simple_self L⟮t⟯ a⟩
  have hlg : 0 ≤ w553964 (b.1 a) := by
    unfold w553964
    exact neg_nonneg.mpr (Real.log_nonpos (by positivity) (by exact_mod_cast ha))
  have w112245 : (π b).v494659 0 a' := by
    right
    have h := w472461 b a'
    change w553964 (b.1 a) = _ at h
    rw [h] at hlg
    exact_mod_cast nonneg_of_mul_nonneg_left hlg hpos
  have h1 := c.w701526 L N.1 (π b) a' w112245
  refine ⟨(π b).val a', ?_⟩
  have hcoe : a - algebraMap L Ω ((π b).val a') = ((a' - algebraMap L N.1 ((π b).val a') : N.1) : Ω) := rfl
  rw [hcoe]
  rcases h1 with h0 | h1
  · rw [h0]; simp
  · have h := w472461 b (a' - algebraMap L N.1 ((π b).val a'))
    have hl : 0 < w553964 (b.1 ((a' - algebraMap L N.1 ((π b).val a') : N.1) : Ω)) := by
      rw [h]
      have : (1 : ℝ) ≤ ((π b).v121985 (a' - algebraMap L N.1 ((π b).val a')) : ℝ) := by exact_mod_cast h1
      nlinarith
    by_contra hn
    rw [not_lt] at hn
    have : w553964 (b.1 ((a' - algebraMap L N.1 ((π b).val a') : N.1) : Ω)) ≤ 0 := by
      unfold w553964
      exact neg_nonpos.mpr (Real.log_nonneg (by exact_mod_cast hn))
    linarith

end w439130.w902588
