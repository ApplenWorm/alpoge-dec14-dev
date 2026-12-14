module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Meromorphic.NormalForm

@[expose] public section

namespace w920300.w930170

open Complex

theorem w725925 {ι : Type} [Fintype ι] (F : ι → ℂ → ℂ) (n : ι → ℤ)
    (hF : ∀ i, Differentiable ℂ (F i)) (w203289 : ∀ i, ∀ s : ℂ, 1 < s.re → F i s ≠ 0)
    (w472461 : ∀ z : ℂ, 0 ≤ ∑ i, n i * (analyticOrderNatAt (F i) z : ℤ)) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, (∀ i, F i s ≠ 0) → f s = ∏ i, F i s ^ n i := by
  classical
  have hA : ∀ i, AnalyticOnNhd ℂ (F i) Set.univ := fun i z _ => (hF i).analyticAt z
  have hfin : ∀ i z, analyticOrderAt (F i) z ≠ ⊤ := by
    intro i z htop
    have h0 : Set.EqOn (F i) 0 Set.univ :=
      (hA i).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z)
        (analyticOrderAt_eq_top.mp htop)
    exact w203289 i 2 (by norm_num) (h0 (Set.mem_univ _))
  have hmi : ∀ i z, MeromorphicAt (fun x => F i x ^ n i) z := fun i z =>
    ((hA i z trivial).meromorphicAt).zpow (n i)
  set g : ℂ → ℂ := fun x => ∏ i, F i x ^ n i with hg
  have hgm : MeromorphicOn g Set.univ := fun z _ => MeromorphicAt.fun_prod (fun i _ => hmi i z)
  refine ⟨toMeromorphicNFOn g Set.univ, ?_, ?_⟩
  · intro z
    have hNF := meromorphicNFOn_toMeromorphicNFOn g Set.univ (Set.mem_univ z)
    have heq : meromorphicOrderAt (toMeromorphicNFOn g Set.univ) z = meromorphicOrderAt g z :=
      meromorphicOrderAt_congr (hgm.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z))
    have w220495 : ∀ i, meromorphicOrderAt (fun x => F i x ^ n i) z =
        ((n i * (analyticOrderNatAt (F i) z : ℤ) : ℤ) : WithTop ℤ) := by
      intro i
      change meromorphicOrderAt (F i ^ n i) z = _
      rw [meromorphicOrderAt_zpow (hA i z trivial).meromorphicAt,
        (hA i z trivial).meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt (hfin i z)]
      simp
    have hnn : 0 ≤ meromorphicOrderAt g z := by
      rw [hg, meromorphicOrderAt_fun_prod (fun i _ => hmi i z)]
      simp_rw [w220495]
      rw [← WithTop.coe_sum]
      exact_mod_cast w472461 z
    rw [← heq] at hnn
    exact (hNF.meromorphicOrderAt_nonneg_iff_analyticAt.mp hnn).differentiableAt
  · intro s hs
    have w728137 : AnalyticAt ℂ (∏ i ∈ Finset.univ, F i ^ n i) s :=
      Finset.analyticAt_prod _ (fun i _ => (hA i s trivial).zpow (hs i))
    have han : AnalyticAt ℂ g s := by
      convert w728137 using 1
      ext x
      simp [hg, Finset.prod_apply]
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hgm (Set.mem_univ s),
      toMeromorphicNFAt_eq_self.mpr han.meromorphicNFAt]

end w920300.w930170
