import Mathlib
import P.M43182

namespace v648205

namespace w507089

namespace w836705

namespace v349236

open scoped TensorProduct

variable {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]

theorem w801692 [FiniteDimensional K M] (σ : M ≃ₐ[K] M)
    (hσ : ∀ τ : M ≃ₐ[K] M, τ ∈ Subgroup.zpowers σ) (x : F ⊗[K] M) :
    w225675 K M F x = ∏ i ∈ Finset.range (orderOf σ), v089970 K M F (σ ^ i) x := by
  unfold w225675
  symm
  refine Finset.prod_nbij (fun i => σ ^ i) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a ha b hb hab
    have ha' : a < orderOf σ := Finset.mem_range.mp ha
    have hb' : b < orderOf σ := Finset.mem_range.mp hb
    exact pow_injOn_Iio_orderOf ha' hb' hab
  · intro τ _
    obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers).mpr (hσ τ)
    refine ⟨k % orderOf σ, ?_, ?_⟩
    · exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ (orderOf_pos σ)))
    · simp only
      rw [pow_mod_orderOf]
      exact hk
  · intro _ _
    rfl

end v349236

end w836705

end w507089

end v648205
