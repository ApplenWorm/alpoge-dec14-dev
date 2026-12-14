module
public import P.M80690

@[expose] public section

noncomputable section
namespace w439130.w642147.Frame.v349236
open NumberField

theorem w085044 : w748709 := by
  intro F _ _ x hx
  have hfin : (Function.mulSupport fun w : FinitePlace F => w x).Finite := FinitePlace.hasFiniteMulSupport hx
  have hsub : (Function.support fun w : FinitePlace F => Real.log (w x)) ⊆
      Function.mulSupport fun w : FinitePlace F => w x := by
    intro w hw h
    exact hw (by simp only at h ⊢; rw [h, Real.log_one])
  refine ⟨hfin.subset hsub, ?_⟩
  have w617967 : ∀ w : FinitePlace F, 0 < w x := fun w => w.pos_iff.2 hx
  have w582015 : ∀ v : InfinitePlace F, 0 < v x := fun v => v.pos_iff.2 hx
  have key := prod_abs_eq_one hx
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset) (by simp)] at key
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by simpa using hsub)]
  have w463900 := congrArg Real.log key
  rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.2 fun v _ => (pow_pos (w582015 v) _).ne')
    (Finset.prod_ne_zero_iff.2 fun w _ => (w617967 w).ne'), Real.log_prod (fun v _ => (pow_pos (w582015 v) _).ne'),
    Real.log_prod (fun w _ => (w617967 w).ne')] at w463900
  simpa only [Real.log_pow] using w463900

end w439130.w642147.Frame.v349236
