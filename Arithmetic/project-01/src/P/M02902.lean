module

public import P.M64109

@[expose] public section

namespace w439130.w611278.v160468

theorem w814986 : w192765 := by
  intro g n n' r ι B S R K J L _ _ _ _ _ _ _ 𝒟 μ hrank z γ
  have one_mem : (1 : K) ∈ 𝒟.v124024 n := fun c => by
    simpa using pow_mem (𝒟.w020495 c) n
  have w578199 : ¬LinearIndependent R (fun k => Option.elim k ⟨1, one_mem⟩ z) := fun h => by
    have := h.cardinal_le_rank.trans hrank
    simp at this
  obtain ⟨c, hc, k, hk⟩ := Fintype.not_linearIndependent_iff.mp w578199
  have w110546 : 𝒟.v690442 ⟨1, one_mem⟩ = 0 := by
    ext a
    simp [w194980.v690442]
  have hsum : ∑ j, c (some j) • 𝒟.v690442 (z j) = 0 := by
    have := congrArg 𝒟.v690442 hc
    simp only [Fintype.sum_option, Option.elim, map_add, map_smul, map_sum, w110546, smul_zero,
      zero_add, map_zero] at this
    exact this
  have w713276 : (fun j => c (some j)) ≠ 0 := by
    intro h0
    have w918091 : ∀ j, c (some j) = 0 := fun j => congrFun h0 j
    have hnone : c none = 0 := by
      apply 𝒟.injective
      have := congrArg Subtype.val hc
      simpa [Fintype.sum_option, w918091, Algebra.smul_def] using this
    rcases k with _ | j
    · exact hk hnone
    · exact hk (w918091 j)
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, w713276, ?_⟩
  ext i
  simpa [Matrix.mulVec, dotProduct, mul_comm, map_sum] using congrArg (μ.form (γ i)) hsum

end w439130.w611278.v160468
