module

public import Mathlib

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology

theorem w451543 {f V : ℂ → ℂ} {ρ : ℂ} (hf : AnalyticAt ℂ f ρ)
    (hV : ContinuousAt V ρ) (h0 : f ρ = 0)
    (w908484 : ∀ᶠ z in 𝓝 ρ, deriv f z = -(V z * f z)) :
    ∀ᶠ z in 𝓝 ρ, f z = 0 := by
  by_contra w713276
  obtain ⟨n, g, hg, w206356, hfg⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr w713276
  have hn : n ≠ 0 := by
    rintro rfl
    have h1 := hfg.self_of_nhds
    rw [pow_zero, one_smul] at h1
    exact w206356 (h1 ▸ h0)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hfg' : f =ᶠ[𝓝 ρ] fun z => (z - ρ) ^ (m + 1) * g z :=
    hfg.mono fun z hz => by rw [hz, smul_eq_mul]
  have hk : ∀ᶠ z in 𝓝[≠] ρ,
      ((m : ℂ) + 1) * g z + (z - ρ) * (deriv g z + V z * g z) = 0 := by
    have w000881 := hfg'.deriv.and (w908484.and (hfg'.and hg.eventually_analyticAt))
    filter_upwards [nhdsWithin_le_nhds w000881, self_mem_nhdsWithin] with z hz hzρ
    obtain ⟨w441784, w586466, hfz, w101753⟩ := hz
    have hzρ' : z - ρ ≠ 0 := sub_ne_zero.mpr hzρ
    have hD := ((((hasDerivAt_id' z).sub_const ρ).pow (m + 1)).mul
      w101753.differentiableAt.hasDerivAt).deriv
    have w180622 := w441784.trans hD
    simp only [Nat.add_sub_cancel, mul_one, Pi.pow_apply] at w180622
    push_cast at w180622
    apply mul_left_cancel₀ (pow_ne_zero m hzρ')
    linear_combination -w180622 + w586466 - V z * hfz
  have w860707 : ContinuousAt
      (fun z => ((m : ℂ) + 1) * g z + (z - ρ) * (deriv g z + V z * g z)) ρ :=
    (continuousAt_const.mul hg.continuousAt).add ((continuousAt_id.sub continuousAt_const).mul
      (hg.deriv.continuousAt.add (hV.mul hg.continuousAt)))
  have hlim := tendsto_nhds_unique (w860707.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (hk.mono fun z hz => hz.symm))
  simp only [sub_self, zero_mul, add_zero] at hlim
  rcases mul_eq_zero.mp hlim with h1 | h1
  · exact Nat.cast_add_one_ne_zero m h1
  · exact w206356 h1

end w883580
