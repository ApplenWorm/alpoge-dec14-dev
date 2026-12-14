module
public import P.M48077

@[expose] public section

noncomputable section
namespace w439130.v262029.w487073.v631890
open NumberField

namespace w107999

theorem w317354 {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) (w : FinitePlace F) :
    w x ≠ 0 := by
  simpa using hx

theorem w151223 {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) (v : InfinitePlace F) :
    v x ≠ 0 := by
  simpa using hx

theorem v559751 {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    Real.log (∏ᶠ w : FinitePlace F, w x) = ∑ᶠ w : FinitePlace F, Real.log (w x) := by
  have hfin : (Function.mulSupport fun w : FinitePlace F => w x).Finite := FinitePlace.hasFiniteMulSupport hx
  have hsub : Function.support (fun w : FinitePlace F => Real.log (w x)) ⊆ hfin.toFinset := by
    intro w hw
    simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport]
    intro h1
    exact hw (by simp [h1])
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset) (by simp),
    finsum_eq_sum_of_support_subset _ hsub,
    Real.log_prod]
  intro w _
  exact w317354 hx w

theorem w327895 {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    Real.log (∏ v : InfinitePlace F, v x ^ v.mult) = ∑ v : InfinitePlace F, v.mult * Real.log (v x) := by
  rw [Real.log_prod]
  · simp [Real.log_pow]
  · intro v _
    exact pow_ne_zero _ (w151223 hx v)

end w107999

open w107999 in
theorem w315130 : w107999 := by
  intro F _ _ x hx
  have h := congrArg Real.log (prod_abs_eq_one hx)
  rw [Real.log_mul, w327895 hx, v559751 hx, Real.log_one] at h
  · exact h
  · exact Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (w151223 hx v)
  · rw [FinitePlace.prod_eq_inv_abs_norm hx]
    simpa using hx

end w439130.v262029.w487073.v631890
