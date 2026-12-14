module
public import P.M07080
public import P.M62057

@[expose] public section

open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

noncomputable section

namespace UpperHalfPlane

private theorem w873186 {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (z : ℍ) : AnalyticOnNhd ℂ (fun w ↦ F (ofComplex (w226853 z w))) (Metric.ball 0 1) := by
  have h₁ : DifferentiableOn ℂ (F ∘ ofComplex) {w : ℂ | 0 < w.im} := mdifferentiable_iff.mp hF
  have h₂ : DifferentiableOn ℂ ((F ∘ ofComplex) ∘ w226853 z) (Metric.ball 0 1) :=
    h₁.comp (w175299 z).differentiableOn
      fun w hw ↦ w051282 z (mem_ball_zero_iff.mp hw)
  exact h₂.analyticOnNhd Metric.isOpen_ball

private theorem w486542 {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Metric.sphere (0 : ℂ) |r| ⊆ Metric.ball 0 1 := by
  intro w hw
  rw [mem_sphere_zero_iff_norm, abs_of_nonneg hr₀] at hw
  rw [mem_ball_zero_iff, hw]
  exact hr₁

private theorem w109563 (F : ℍ → ℂ) (k : ℝ) (z : ℍ) {w : ℂ}
    (hw : ‖w‖ < 1) (hF : F (ofComplex (w226853 z w)) ≠ 0) :
    Real.log (w556623 k F (ofComplex (w226853 z w))) =
      Real.log ‖F (ofComplex (w226853 z w))‖ + k * Real.log (w226853 z w).im := by
  have w588651 := w051282 z hw
  have hcoe : (ofComplex (w226853 z w)).im = (w226853 z w).im := by
    rw [ofComplex_apply_of_im_pos w588651]
    rfl
  rw [w556623, hcoe, Real.log_mul (norm_ne_zero_iff.mpr hF) (Real.rpow_pos_of_pos w588651 k).ne',
    Real.log_rpow w588651]

private theorem w114630 (k : ℝ) (z : ℍ) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr₁ : r < 1) : CircleIntegrable (fun w ↦ k * Real.log (w226853 z w).im) 0 r := by
  have hsub := w486542 hr₀ hr₁
  refine ContinuousOn.circleIntegrable' (continuousOn_const.mul (ContinuousOn.log ?_ ?_))
  · exact Complex.continuous_im.comp_continuousOn
      ((w175299 z).continuousOn.mono hsub)
  · exact fun w hw ↦ (w051282 z (mem_ball_zero_iff.mp (hsub hw))).ne'

private theorem w540876 {F : ℍ → ℂ} (k : ℝ) (z : ℍ) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr₁ : r < 1)
    (w713276 : ∀ᶠ w in Filter.codiscreteWithin (Metric.ball (0 : ℂ) 1),
      F (ofComplex (w226853 z w)) ≠ 0) :
    (fun w ↦ Real.log (w556623 k F (ofComplex (w226853 z w)))) =ᶠ[
      Filter.codiscreteWithin (Metric.sphere (0 : ℂ) |r|)]
      fun w ↦ Real.log ‖F (ofComplex (w226853 z w))‖ + k * Real.log (w226853 z w).im := by
  have hsub := w486542 hr₀ hr₁
  filter_upwards [Filter.codiscreteWithin_mono hsub w713276,
    Filter.self_mem_codiscreteWithin (Metric.sphere (0 : ℂ) |r|)] with w hw hws
  exact w109563 F k z (mem_ball_zero_iff.mp (hsub hws)) hw

theorem w357918 {F : ℍ → ℂ}
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) (k : ℝ) (z : ℍ) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    CircleIntegrable (fun w ↦ Real.log (w556623 k F (ofComplex (w226853 z w)))) 0 r := by
  rcases (w873186 hF z).eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_ball (0 : ℂ) 1).isPreconnected with h0 | w713276
  · have hsub := w486542 hr₀ hr₁
    refine (circleIntegrable_congr fun w hw ↦ ?_).mpr (circleIntegrable_const 0 0 r)
    have h := h0 (hsub hw)
    simp only [Pi.zero_apply] at h
    simp [w556623, h]
  · exact ((w107158 hF z hr₀ hr₁).add
      (w114630 k z hr₀ hr₁)).congr_codiscreteWithin
      (w540876 k z hr₀ hr₁ w713276).symm

theorem w461066 {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (k : ℝ) {z : ℍ} (hz : F z ≠ 0) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Real.log (w556623 k F z) ≤
      Real.circleAverage (fun w ↦ Real.log (w556623 k F (ofComplex (w226853 z w)))) 0 r -
        k * Real.log (1 - r ^ 2) := by
  have w107972 : F (ofComplex (w226853 z 0)) = F z := by rw [w291398, ofComplex_apply]
  rcases hr₀.eq_or_lt with rfl | hr
  · simp [w291398, ofComplex_apply]
  have w817746 : Real.log (w556623 k F z) = Real.log ‖F z‖ + k * Real.log z.im := by
    rw [w556623, Real.log_mul (norm_ne_zero_iff.mpr hz) (Real.rpow_pos_of_pos z.im_pos k).ne',
      Real.log_rpow z.im_pos]
  rcases (w873186 hF z).eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_ball (0 : ℂ) 1).isPreconnected with h0 | w713276
  · have h := h0 (Metric.mem_ball_self one_pos)
    simp only [Pi.zero_apply, w107972] at h
    exact absurd h hz
  have w081924 : Real.circleAverage
      (fun w ↦ Real.log ‖F (ofComplex (w226853 z w))‖ + k * Real.log (w226853 z w).im) 0 r =
      Real.circleAverage (fun w ↦ Real.log ‖F (ofComplex (w226853 z w))‖) 0 r +
        Real.circleAverage (fun w ↦ k * Real.log (w226853 z w).im) 0 r :=
    Real.circleAverage_add (w107158 hF z hr₀ hr₁)
      (w114630 k z hr₀ hr₁)
  have w588651 : Real.circleAverage (fun w ↦ k * Real.log (w226853 z w).im) 0 r =
      k * (Real.log z.im + Real.log (1 - r ^ 2)) := by
    rw [← w466599 z hr₀ hr₁]
    exact Real.circleAverage_fun_smul (𝕜 := ℝ) (E := ℝ) (a := k)
  have w513829 := w643662 hF hz hr₀ hr₁
  rw [Real.circleAverage_congr_codiscreteWithin (w540876 k z hr₀ hr₁ w713276)
    hr.ne', w081924, w588651, w817746]
  linarith [mul_add k (Real.log z.im) (Real.log (1 - r ^ 2))]

end UpperHalfPlane
