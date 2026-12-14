module
public import P.M94702

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module

theorem w601395 {L : Type} [Field L] [NumberField L] (F : ℝ → ℝ) (x : L) :
    ∑ σ : L →+* ℂ, F ‖σ x‖ = ∑ v : InfinitePlace L, (v.mult : ℝ) * F (v x) := by
  classical
  rw [← Finset.univ.sum_fiberwise (fun σ : L →+* ℂ => InfinitePlace.mk σ)]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h : ∀ σ ∈ ({σ | InfinitePlace.mk σ = v} : Finset (L →+* ℂ)), F ‖σ x‖ = F (v x) := by
    intro σ hσ
    rw [(Finset.mem_filter.mp hσ).2.symm, InfinitePlace.apply]
  rw [Finset.sum_congr rfl h, Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]

end w387988
