module
public import P.M25666

@[expose] public section

namespace w387988

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem w185846 {D w : ℂ → ℂ} (hD : AnalyticAt ℂ D 0) (hw : AnalyticAt ℂ w 0)
    (h0 : ∀ k ≤ 4, iteratedDeriv k D 0 = 0)
    (hE : ∀ᶠ z in 𝓝 0, z ^ 2 * iteratedDeriv 2 D z - 12 * D z = z ^ 2 * w z * D z) :
    D =ᶠ[𝓝 0] 0 := by
  by_contra w713276
  have h5 : ((5 : ℕ) : ℕ∞) ≤ analyticOrderAt D 0 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hD).2 fun i hi => h0 i (by omega)
  obtain ⟨m, g, hg, hg0, w105040⟩ := hD.exists_eventuallyEq_pow_smul_nonzero_iff.2 w713276
  have hm : analyticOrderAt D 0 = m := hD.analyticOrderAt_eq_natCast.2 ⟨g, hg, hg0, w105040⟩
  have w743280 : 5 ≤ m := by rw [hm] at h5; exact_mod_cast h5
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  simp only [sub_zero, smul_eq_mul] at w105040
  set G : ℂ → ℂ := fun z => z ^ (n + 2) * g z with w281082
  set H₁ : ℂ → ℂ := fun z => ((n : ℂ) + 2) * z ^ (n + 1) * g z + z ^ (n + 2) * deriv g z
    with w873820
  set H₂ : ℂ → ℂ := fun z => ((n : ℂ) + 2) * ((n : ℂ) + 1) * z ^ n * g z
    + 2 * ((n : ℂ) + 2) * z ^ (n + 1) * deriv g z + z ^ (n + 2) * deriv (deriv g) z with w391088
  have w536993 : D =ᶠ[𝓝 0] G := w105040
  have hG₁ : deriv G =ᶠ[𝓝 0] H₁ := by
    filter_upwards [hg.eventually_analyticAt] with z hz
    have := (hasDerivAt_pow (n + 2) z).mul hz.differentiableAt.hasDerivAt
    rw [show deriv G z = _ from this.deriv]
    simp only [w873820, show n + 2 - 1 = n + 1 by omega]
    push_cast
    ring
  have hH₁ : deriv H₁ =ᶠ[𝓝 0] H₂ := by
    filter_upwards [hg.eventually_analyticAt] with z hz
    have := (((hasDerivAt_pow (n + 1) z).const_mul ((n : ℂ) + 2)).mul
      hz.differentiableAt.hasDerivAt).add
      ((hasDerivAt_pow (n + 2) z).mul hz.deriv.differentiableAt.hasDerivAt)
    rw [show deriv H₁ z = _ from this.deriv]
    simp only [w391088, show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega]
    push_cast
    ring
  have h2 : iteratedDeriv 2 D =ᶠ[𝓝 0] H₂ := by
    refine (w536993.iteratedDeriv 2).trans ?_
    have e : iteratedDeriv 2 G = deriv (deriv G) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [e]
    exact hG₁.deriv.trans hH₁
  set L : ℂ → ℂ := fun z => (((n : ℂ) + 2) * ((n : ℂ) + 1) - 12) * g z
    + 2 * ((n : ℂ) + 2) * z * deriv g z + z ^ 2 * deriv (deriv g) z - z ^ 2 * w z * g z
    with w842274
  have hL : ∀ᶠ z in 𝓝[≠] (0 : ℂ), L z = 0 := by
    filter_upwards [nhdsWithin_le_nhds (hE.and (w536993.and h2)), self_mem_nhdsWithin]
      with z ⟨hz, w382856, hz2⟩ w333658
    have w353545 : z ≠ 0 := w333658
    rw [w382856, hz2] at hz
    have key : z ^ (n + 2) * L z = 0 := by
      simp only [w842274, w391088, w281082] at hz ⊢
      linear_combination hz
    exact (mul_eq_zero.1 key).resolve_left (pow_ne_zero _ w353545)
  have hLc : ContinuousAt L 0 := by
    have c1 := hg.continuousAt
    have c2 := hg.deriv.continuousAt
    have w915672 := hg.deriv.deriv.continuousAt
    have w905775 := hw.continuousAt
    simp only [w842274]
    fun_prop
  have := NormedField.nhdsNE_neBot (0 : ℂ)
  have w262360 : L 0 = 0 :=
    tendsto_nhds_unique (hLc.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hL.mono fun z hz => hz.symm))
  have hc : ((n : ℂ) + 2) * ((n : ℂ) + 1) - 12 ≠ 0 := by
    have hn : 3 ≤ n := by omega
    have : ((n + 2) * (n + 1) : ℕ) ≠ 12 := by nlinarith
    intro h
    apply this
    exact_mod_cast sub_eq_zero.1 h
  simp only [w842274, zero_pow two_ne_zero, mul_zero, zero_mul, add_zero, sub_zero] at w262360
  exact hg0 ((mul_eq_zero.1 w262360).resolve_left hc)

end w387988
