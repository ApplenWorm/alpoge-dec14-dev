import Mathlib
import P.M64212
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace w810138.w468798

theorem w543599 : w858269 := by
  intro κ _ y A t0 hy hA w908484 h0
  have hY : AnalyticAt ℂ y t0 := AnalyticAt.pi (f := fun k t => y t k) hy
  by_contra w713276
  obtain ⟨n, g, hg, hg0, hfg⟩ := hY.exists_eventuallyEq_pow_smul_nonzero_iff.2 w713276
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    rcases n with _ | m
    · exact absurd (by simpa [h0] using hfg.self_of_nhds.symm) hg0
    · exact ⟨m, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, g t0 k ≠ 0 := by
    by_contra h
    push Not at h
    exact hg0 (funext h)
  have w783857 : ∀ l, AnalyticAt ℂ (fun t => g t l) t0 :=
    (analyticAt_pi_iff (f := fun l t => g t l)).1 hg
  set F : ℂ → ℂ := fun t => ∑ l, A t k l * g t l - deriv (fun s => g s k) t with hF
  have w036682 : ∀ᶠ t in 𝓝[≠] t0, (m + 1 : ℂ) * g t k = (t - t0) * F t := by
    filter_upwards [nhdsWithin_le_nhds (w908484.and (hfg.eventually_nhds.and
      hg.eventually_analyticAt)), self_mem_nhdsWithin] with t ⟨hd, hyg, hgt⟩ ht
    have w183632 : (t - t0) ^ m ≠ 0 := pow_ne_zero m (sub_ne_zero.2 ht)
    have w259506 : DifferentiableAt ℂ (fun s => g s k) t :=
      ((analyticAt_pi_iff (f := fun l s => g s l)).1 hgt k).differentiableAt
    have hloc : (fun s => y s k) =ᶠ[𝓝 t] fun s => (s - t0) ^ (m + 1) * g s k := by
      filter_upwards [hyg] with s hs
      simp [hs]
    have w462571 : HasDerivAt (fun s => (s - t0) ^ (m + 1)) ((m + 1 : ℂ) * (t - t0) ^ m) t := by
      simpa using ((hasDerivAt_id t).sub_const t0).fun_pow (m + 1)
    have w197245 : deriv (fun s => y s k) t =
        (m + 1 : ℂ) * (t - t0) ^ m * g t k + (t - t0) ^ (m + 1) * deriv (fun s => g s k) t := by
      rw [hloc.deriv_eq]
      exact (w462571.mul w259506.hasDerivAt).deriv
    have hsum : ∑ l, A t k l * y t l = (t - t0) ^ (m + 1) * ∑ l, A t k l * g t l := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have := congrFun hyg.self_of_nhds l
      simp only [Pi.smul_apply, smul_eq_mul] at this
      rw [this]
      ring
    have heq := hd k
    rw [w197245, hsum] at heq
    apply mul_left_cancel₀ w183632
    simp only [hF]
    linear_combination heq
  have w539986 : ∀ l, ContinuousAt (fun t => A t k l) t0 := fun l => (hA k l).continuousAt
  have w073013 : ∀ l, ContinuousAt (fun t => g t l) t0 := fun l => (w783857 l).continuousAt
  have hdc : ContinuousAt (fun t => deriv (fun s => g s k) t) t0 := (w783857 k).deriv.continuousAt
  have hFc : ContinuousAt F t0 := by
    simp only [hF]
    fun_prop
  have e1 : Tendsto (fun t => (m + 1 : ℂ) * g t k) (𝓝[≠] t0) (𝓝 ((m + 1 : ℂ) * g t0 k)) :=
    ((w073013 k).const_mul _).tendsto.mono_left nhdsWithin_le_nhds
  have e2 : Tendsto (fun t => (t - t0) * F t) (𝓝[≠] t0) (𝓝 ((t0 - t0) * F t0)) :=
    (((continuousAt_id.sub continuousAt_const).mul hFc).tendsto).mono_left nhdsWithin_le_nhds
  have hlim := tendsto_nhds_unique e1 (e2.congr' (w036682.mono fun t ht => ht.symm))
  rw [sub_self, zero_mul] at hlim
  exact hk ((mul_eq_zero.1 hlim).resolve_left (Nat.cast_add_one_ne_zero m))

end w810138.w468798
