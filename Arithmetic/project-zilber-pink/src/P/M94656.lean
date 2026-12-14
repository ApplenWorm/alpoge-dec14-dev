import Mathlib
import P.M06423
set_option autoImplicit false

noncomputable section
namespace w581521.w926680
open Matrix Complex
open Metric Filter Topology

theorem w471502 : w751264 := by
  intro F s p M hs hp hF hper hM hlim
  classical
  have hUo : IsOpen {z : ℂ | -2 * s < z.im} := isOpen_lt continuous_const Complex.continuous_im
  set G : ℂ → ℂ := fun z => if -2 * s < z.im then F z else 0 with w281082
  have w896535 : Function.Periodic G (p : ℂ) := by
    intro z
    simp only [w281082, Complex.add_im, Complex.ofReal_im, add_zero]
    split_ifs with h
    · exact hper z h
    · rfl
  have w927910 : ∀ z : ℂ, -2 * s < z.im → G =ᶠ[𝓝 z] F := by
    intro z hz
    filter_upwards [hUo.mem_nhds hz] with w hw
    simp only [w281082, if_pos (show -2 * s < w.im from hw)]
  have w779249 : ∀ z : ℂ, -2 * s < z.im → DifferentiableAt ℂ G z := by
    intro z hz
    exact (hF.differentiableAt (hUo.mem_nhds hz)).congr_of_eventuallyEq (w927910 z hz)
  have w000881 : ∀ᶠ z in comap Complex.im atTop, 0 < z.im :=
    Filter.tendsto_comap.eventually (eventually_gt_atTop 0)
  have w460455 : Tendsto G (comap Complex.im atTop) (𝓝 0) := by
    refine Tendsto.congr' ?_ hlim
    filter_upwards [w000881] with z hz
    simp only [w281082, if_pos (show -2 * s < z.im by linarith)]
  have w938110 : ∀ᶠ z in comap Complex.im atTop, DifferentiableAt ℂ G z := by
    filter_upwards [w000881] with z hz
    exact w779249 z (by linarith)
  set Φ := Function.Periodic.cuspFunction p G with hΦ
  have w248082 : Φ 0 = 0 := Function.Periodic.cuspFunction_zero_of_zero_at_inf hp w460455
  have w843054 : DifferentiableAt ℂ Φ 0 :=
    Function.Periodic.differentiableAt_cuspFunction_zero hp w896535 w938110
      (Filter.ZeroAtFilter.boundedAtFilter w460455)
  have hpi : 0 < Real.pi := Real.pi_pos
  set R₀ := Real.exp (4 * Real.pi * s / p) with hR₀
  set R₁ := Real.exp (2 * Real.pi * s / p) with hR₁
  have w844396 : 0 < R₁ := Real.exp_pos _
  have w847223 : 1 < R₁ := Real.one_lt_exp_iff.mpr (by positivity)
  have w839169 : R₁ < R₀ := by
    rw [hR₁, hR₀, Real.exp_lt_exp]
    apply div_lt_div_of_pos_right _ hp
    nlinarith
  have w239340 : ∀ q ∈ ball (0 : ℂ) R₀, DifferentiableAt ℂ Φ q := by
    intro q hq
    by_cases w190203 : q = 0
    · subst w190203; exact w843054
    rw [← Function.Periodic.qParam_right_inv hp.ne' w190203]
    apply Function.Periodic.differentiableAt_cuspFunction hp.ne' w896535
    apply w779249
    rw [Function.Periodic.im_invQParam]
    have w516914 : 0 < ‖q‖ := norm_pos_iff.mpr w190203
    have w255358 : ‖q‖ < R₀ := by simpa using hq
    have hL : Real.log ‖q‖ < 4 * Real.pi * s / p := by
      rw [Real.log_lt_iff_lt_exp w516914]; exact w255358
    have hL' : Real.log ‖q‖ * p < 4 * Real.pi * s := (lt_div_iff₀ hp).mp hL
    have : -p / (2 * Real.pi) * Real.log ‖q‖ = -(Real.log ‖q‖ * p) / (2 * Real.pi) := by ring
    rw [this, lt_div_iff₀ (by positivity)]
    nlinarith
  set g := dslope Φ 0 with hg
  have hgd : DifferentiableOn ℂ g (ball (0 : ℂ) R₀) :=
    (differentiableOn_dslope (ball_mem_nhds 0 (by linarith))).2
      (fun q hq => (w239340 q hq).differentiableWithinAt)
  have w825584 : ∀ q ∈ sphere (0 : ℂ) R₁, ‖g q‖ ≤ M / R₁ := by
    intro q hq
    have w516914 : ‖q‖ = R₁ := by simpa using hq
    have w190203 : q ≠ 0 := by
      intro h; rw [h, norm_zero] at w516914; linarith
    rw [hg, dslope_of_ne _ w190203, slope_def_field, w248082, sub_zero, sub_zero, norm_div, w516914]
    apply div_le_div_of_nonneg_right _ w844396.le
    rw [hΦ, Function.Periodic.cuspFunction_eq_of_nonzero _ _ w190203]
    have w588651 : (Function.Periodic.invQParam p q).im = -s := by
      rw [Function.Periodic.im_invQParam, w516914, hR₁, Real.log_exp]
      field_simp
    simp only [w281082, if_pos (show -2 * s < (Function.Periodic.invQParam p q).im by rw [w588651]; linarith)]
    exact hM _ w588651
  have hmax : ‖g 1‖ ≤ M / R₁ := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ w844396.ne']
      exact hgd.mono (closedBall_subset_ball w839169)
    · intro z hz
      rw [frontier_ball _ w844396.ne'] at hz
      exact w825584 z hz
    · rw [closure_ball _ w844396.ne']
      simp [w847223.le]
  have hg1 : g 1 = F 0 := by
    rw [hg, dslope_of_ne _ one_ne_zero, slope_def_field, w248082, sub_zero, sub_zero, div_one]
    have h1 : Function.Periodic.qParam p 0 = 1 := by simp [Function.Periodic.qParam]
    rw [← h1, hΦ, Function.Periodic.eq_cuspFunction hp.ne' w896535 0]
    simp only [w281082, Complex.zero_im]
    rw [if_pos (by linarith)]
  rw [← hg1]
  calc ‖g 1‖ ≤ M / R₁ := hmax
    _ = M * Real.exp (-(2 * Real.pi * s / p)) := by rw [Real.exp_neg, div_eq_mul_inv]

end w581521.w926680
