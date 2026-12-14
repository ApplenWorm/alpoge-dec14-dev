module
public import P.M46644

@[expose] public section

namespace w387988.w875162.w457474

open Filter Topology

private lemma w337713 (Λ : PeriodPair) {z : ℂ} (hz : z ∉ Λ.lattice) :
    HasSum (fun ω : Λ.lattice => 6 / (z - ω) ^ 4) (deriv Λ.derivWeierstrassP z) := by
  have h := Λ.deriv_derivWeierstrassPExcept_self z
  rw [Λ.derivWeierstrassPExcept_of_notMem z hz] at h
  rw [h]
  convert (Λ.hasSum_sumInvPow z (r := 4) (by norm_num)).mul_left 6 using 2 with ω
  rw [div_eq_mul_inv, show (z - (ω : ℂ)) ^ 4 = ((ω : ℂ) - z) ^ 4 by ring]

private lemma w535419 (Λ : PeriodPair) {z : ℂ} (hz : z ∉ Λ.lattice) :
    Λ.derivWeierstrassP z *
      (2 * deriv Λ.derivWeierstrassP z - 12 * Λ.weierstrassP z ^ 2 + Λ.g₂) = 0 := by
  have hU : IsOpen (Λ.lattice : Set ℂ)ᶜ := Λ.isClosed_lattice.isOpen_compl
  have hP : HasDerivAt Λ.weierstrassP (Λ.derivWeierstrassP z) z := by
    have := (Λ.differentiableOn_weierstrassP.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    rwa [PeriodPair.deriv_weierstrassP] at this
  have hP' : HasDerivAt Λ.derivWeierstrassP (deriv Λ.derivWeierstrassP z) z :=
    (Λ.differentiableOn_derivWeierstrassP.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hF := (hP'.pow 2).sub ((((hP.pow 3).const_mul 4).sub (hP.const_mul Λ.g₂)).sub_const Λ.g₃)
  have h0 : (fun w => Λ.derivWeierstrassP w ^ 2 -
      (4 * Λ.weierstrassP w ^ 3 - Λ.g₂ * Λ.weierstrassP w - Λ.g₃)) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hU.mem_nhds hz] with w hw
    rw [Λ.derivWeierstrassP_sq w hw]
    ring
  have := hF.unique ((hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq h0)
  norm_num at this
  linear_combination this

private lemma w441713 (Λ : PeriodPair) :
    ¬ Set.EqOn Λ.derivWeierstrassP 0 (Λ.lattice : Set ℂ)ᶜ := by
  intro h
  have hc : ContinuousAt (fun w => w ^ 3 * Λ.derivWeierstrassPExcept 0 w) 0 :=
    (continuousAt_id.pow 3).mul (Λ.analyticAt_derivWeierstrassPExcept 0).continuousAt
  have h2 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ^ 3 * Λ.derivWeierstrassPExcept 0 w = 2 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Λ.compl_lattice_sdiff_singleton_mem_nhds 0)] with w hw0 hw
    have w188908 : w ∉ Λ.lattice := fun hm => hw ⟨hm, hw0⟩
    have := Λ.derivWeierstrassPExcept_def 0 w
    simp only [ZeroMemClass.coe_zero, sub_zero, h w188908, Pi.zero_apply, zero_add] at this
    have w492100 : w ≠ 0 := hw0
    rw [this]
    field_simp
  have := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (h2.mono fun _ h => h.symm))
  norm_num at this

theorem w345602 : w984954 := by
  intro Λ z hz
  have hU : IsOpen (Λ.lattice : Set ℂ)ᶜ := Λ.isClosed_lattice.isOpen_compl
  have hconn : IsPreconnected (Λ.lattice : Set ℂ)ᶜ :=
    (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
      (Set.countable_coe_iff.mp (countable_of_Lindelof_of_discrete (X := Λ.lattice)))).isPreconnected
  have hk : ContinuousAt (fun w => 2 * deriv Λ.derivWeierstrassP w - 12 * Λ.weierstrassP w ^ 2 + Λ.g₂) z :=
    ((continuousAt_const.mul (Λ.analyticOnNhd_derivWeierstrassP.deriv z hz).continuousAt).sub
      (continuousAt_const.mul ((Λ.analyticOnNhd_weierstrassP z hz).continuousAt.pow 2))).add
      continuousAt_const
  rcases (Λ.analyticOnNhd_derivWeierstrassP z hz).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact absurd (Λ.analyticOnNhd_derivWeierstrassP.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hconn hz h) (w441713 Λ)
  have w532320 : ∀ᶠ w in 𝓝[≠] z,
      2 * deriv Λ.derivWeierstrassP w - 12 * Λ.weierstrassP w ^ 2 + Λ.g₂ = 0 := by
    filter_upwards [h, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz)] with w hw w616946
    exact (mul_eq_zero.mp (w535419 Λ w616946)).resolve_left hw
  have w333658 := tendsto_nhds_unique (hk.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (w532320.mono fun _ h => h.symm))
  convert w337713 Λ hz using 1
  linear_combination (-1 / 2 : ℂ) * w333658

end w387988.w875162.w457474
