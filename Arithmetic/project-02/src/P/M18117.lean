import Mathlib

open MeasureTheory Set Real

namespace w439130.w705092.w151119.w438592.w643926.w153578

private lemma w659726 {f : ℂ → ℂ} {r : ℝ} (hf : ContinuousOn f (Metric.ball 0 r)) :
    Measurable ((Metric.ball (0 : ℂ) r).indicator fun s => ENNReal.ofReal (‖f s‖ ^ 2)) := by
  classical
  have h1 : Measurable ((Metric.ball (0 : ℂ) r).piecewise f 0) :=
    hf.measurable_piecewise continuousOn_const measurableSet_ball
  have h2 : Measurable fun s => ENNReal.ofReal (‖(Metric.ball (0 : ℂ) r).piecewise f 0 s‖ ^ 2) := by
    fun_prop
  convert h2 using 1
  ext s
  by_cases hs : s ∈ Metric.ball (0 : ℂ) r <;> simp [Set.indicator, Set.piecewise, hs]

private lemma w013409 (t θ : ℝ) :
    Complex.polarCoord.symm (t, θ) = circleMap 0 t θ := by
  rw [Complex.polarCoord_symm_apply, circleMap, zero_add, Complex.exp_mul_I]
  simp [Complex.ofReal_cos, Complex.ofReal_sin]

private lemma w598016 : Measurable Complex.polarCoord.symm := by
  have : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
      fun p => (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) := by
    funext p; exact Complex.polarCoord_symm_apply p
  rw [this]
  exact Continuous.measurable (by fun_prop)

private lemma w806678 {f : ℂ → ℂ} {r t : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) (ht : 0 < t) (w592256 : t < r) :
    ENNReal.ofReal (2 * π * ‖f 0‖ ^ 2) ≤
      ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (‖f (circleMap 0 t θ)‖ ^ 2) := by
  have hsub : Metric.closedBall (0 : ℂ) t ⊆ Metric.ball 0 r := Metric.closedBall_subset_ball w592256
  have hdc : DiffContOnCl ℂ (fun z => f z ^ 2) (Metric.ball 0 |t|) := by
    apply DifferentiableOn.diffContOnCl
    rw [abs_of_pos ht, closure_ball _ ht.ne']
    exact (hf.pow 2).mono hsub
  have w495259 : circleAverage (fun z => f z ^ 2) 0 t = f 0 ^ 2 := hdc.circleAverage
  have hcont : Continuous fun θ => ‖f (circleMap 0 t θ)‖ ^ 2 := by
    have : Continuous fun θ => f (circleMap 0 t θ) :=
      hf.continuousOn.comp_continuous (continuous_circleMap 0 t) fun θ => hsub (by
        simp [Metric.mem_closedBall, abs_of_pos ht])
    exact (continuous_norm.comp this).pow 2
  have hper : ∫ θ in (0 : ℝ)..2 * π, ‖f (circleMap 0 t θ)‖ ^ 2 =
      ∫ θ in (-π)..π, ‖f (circleMap 0 t θ)‖ ^ 2 := by
    have hp : Function.Periodic (fun θ => ‖f (circleMap 0 t θ)‖ ^ 2) (2 * π) := fun θ => by
      simp only [periodic_circleMap 0 t θ]
    have := hp.intervalIntegral_add_eq 0 (-π)
    simpa [show -π + 2 * π = π by ring] using this
  have hle : 2 * π * ‖f 0‖ ^ 2 ≤ ∫ θ in (-π)..π, ‖f (circleMap 0 t θ)‖ ^ 2 := by
    rw [← hper]
    have h1 : ‖f 0‖ ^ 2 = ‖(2 * π)⁻¹ • ∫ θ in (0 : ℝ)..2 * π, f (circleMap 0 t θ) ^ 2‖ := by
      rw [← norm_pow, ← w495259, circleAverage_def]
    have h2 : ‖∫ θ in (0 : ℝ)..2 * π, f (circleMap 0 t θ) ^ 2‖ ≤
        ∫ θ in (0 : ℝ)..2 * π, ‖f (circleMap 0 t θ) ^ 2‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by positivity)
    rw [h1, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (by positivity)]
    simp only [norm_pow] at h2
    have hpi : 0 < 2 * π := by positivity
    rw [← mul_assoc, mul_inv_cancel₀ hpi.ne', one_mul]
    exact h2
  calc ENNReal.ofReal (2 * π * ‖f 0‖ ^ 2)
      ≤ ENNReal.ofReal (∫ θ in (-π)..π, ‖f (circleMap 0 t θ)‖ ^ 2) := ENNReal.ofReal_le_ofReal hle
    _ = ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (‖f (circleMap 0 t θ)‖ ^ 2) := by
      rw [intervalIntegral.integral_of_le (by linarith [pi_pos]),
        ofReal_integral_eq_lintegral_ofReal]
      · exact setLIntegral_congr Ioo_ae_eq_Ioc.symm
      · exact (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      · exact Filter.Eventually.of_forall fun θ => by positivity

theorem w295495 {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) :
    ENNReal.ofReal (Real.pi * r ^ 2 * ‖f 0‖ ^ 2) ≤
      ∫⁻ s in Metric.ball (0 : ℂ) r, ENNReal.ofReal (‖f s‖ ^ 2) := by
  set g := (Metric.ball (0 : ℂ) r).indicator fun s => ENNReal.ofReal (‖f s‖ ^ 2) with hg
  have hgm : Measurable g := w659726 hf.continuousOn
  rw [← lintegral_indicator measurableSet_ball, ← hg, ← Complex.lintegral_comp_polarCoord_symm,
    polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hF : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 • g (Complex.polarCoord.symm p) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).smul (hgm.comp w598016)
  rw [lintegral_prod _ hF.aemeasurable]
  have hinner : ∀ t ∈ Ioo 0 r, ENNReal.ofReal t * ENNReal.ofReal (2 * π * ‖f 0‖ ^ 2) ≤
      ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (t, θ).1 • g (Complex.polarCoord.symm (t, θ)) := by
    intro t ht
    simp only [smul_eq_mul]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    refine (w806678 hf ht.1 ht.2).trans (le_of_eq ?_)
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    have hm : circleMap 0 t θ ∈ Metric.ball (0 : ℂ) r := by
      simp [Metric.mem_ball, abs_of_pos ht.1, ht.2]
    simp only [w013409, hg, Set.indicator_of_mem hm]
  have w745081 : ∫⁻ t in Ioo 0 r, ENNReal.ofReal t = ENNReal.ofReal (r ^ 2 / 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hr.le, integral_id]
    · congr 1; ring
    · exact (continuous_id.integrableOn_Icc (a := 0) (b := r)).mono_set Ioo_subset_Icc_self
    · exact (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun t ht => ht.1.le)
  calc ENNReal.ofReal (Real.pi * r ^ 2 * ‖f 0‖ ^ 2)
      = ∫⁻ t in Ioo 0 r, ENNReal.ofReal t * ENNReal.ofReal (2 * π * ‖f 0‖ ^ 2) := by
        rw [lintegral_mul_const _ ENNReal.measurable_ofReal, w745081, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ ∫⁻ t in Ioo 0 r, ∫⁻ θ in Ioo (-π) π,
          ENNReal.ofReal (t, θ).1 • g (Complex.polarCoord.symm (t, θ)) :=
        setLIntegral_mono' measurableSet_Ioo hinner
    _ ≤ ∫⁻ t in Ioi 0, ∫⁻ θ in Ioo (-π) π,
          ENNReal.ofReal (t, θ).1 • g (Complex.polarCoord.symm (t, θ)) :=
        lintegral_mono_set Ioo_subset_Ioi_self

end w439130.w705092.w151119.w438592.w643926.w153578
