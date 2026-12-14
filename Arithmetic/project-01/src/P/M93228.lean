import P.M79335

noncomputable section
namespace w439130.v274497
open NumberField

namespace w750937

theorem v559751 {L : Type} [Field L] [NumberField L] {M : L} (hM : M ≠ 0) :
    Real.log (∏ᶠ W : FinitePlace L, W M) = ∑ᶠ W : FinitePlace L, Real.log (W M) := by
  have hfin : (Function.mulSupport fun W : FinitePlace L => W M).Finite :=
    FinitePlace.hasFiniteMulSupport hM
  have hsub : (Function.support fun W : FinitePlace L => Real.log (W M)) ⊆ hfin.toFinset := by
    intro W hW
    simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport]
    intro h1
    exact hW (by simp [h1])
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset) (by simp),
    finsum_eq_sum_of_support_subset _ hsub,
    Real.log_prod]
  intro W _
  exact (map_ne_zero W).mpr hM

end w750937

theorem w123356 : w750937 := by
  intro L _ _ M hM
  have h := NumberField.prod_abs_eq_one hM
  have hinf : ∀ W : InfinitePlace L, W M ^ W.mult ≠ 0 := fun W =>
    pow_ne_zero _ (by simpa using hM)
  have hfin : (∏ᶠ W : FinitePlace L, W M) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    exact zero_ne_one h
  have w463900 := congrArg Real.log h
  rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun W _ => hinf W) hfin,
    Real.log_prod (fun W _ => hinf W), w750937.v559751 hM] at w463900
  simpa [Real.log_pow] using w463900

end w439130.v274497
