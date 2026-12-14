import Mathlib
import P.M33870
import P.M20871
import P.M96595
import P.M51919
import P.M63431

namespace v648205.w538264.w107924

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem w337194 :
    ∃ m : ℕ, 0 < m ∧ ∀ p : Ideal (𝓞 K), p ≠ ⊥ → ∃ x : 𝓞 K, Ideal.span {x} = p ^ m := by
  classical
  refine ⟨Fintype.card (ClassGroup (𝓞 K)), Fintype.card_pos, fun p hp => ?_⟩
  have hp0 : p ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_of_ne_zero hp
  have w527694 : p ^ Fintype.card (ClassGroup (𝓞 K)) ∈ nonZeroDivisors (Ideal (𝓞 K)) := pow_mem hp0 _
  have h1 : ClassGroup.mk0 ⟨p ^ Fintype.card (ClassGroup (𝓞 K)), w527694⟩ = 1 := by
    have e : (⟨p ^ Fintype.card (ClassGroup (𝓞 K)), w527694⟩ : nonZeroDivisors (Ideal (𝓞 K))) =
        (⟨p, hp0⟩ : nonZeroDivisors (Ideal (𝓞 K))) ^ Fintype.card (ClassGroup (𝓞 K)) := rfl
    rw [e, map_pow]
    exact pow_card_eq_one
  have w300189 := (ClassGroup.mk0_eq_one_iff w527694).mp h1
  exact ⟨Submodule.IsPrincipal.generator _, Ideal.span_singleton_generator _⟩

end

end v648205.w538264.w107924
