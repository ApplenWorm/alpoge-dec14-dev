import P.M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w439130.w772194.w967906

private theorem w069511 (k : ℕ) : ContDiff ℝ 2 (w142498 : v506607 k → ℝ) := by
  unfold w142498
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

theorem w677152 (hL : w566298) {k : ℕ} {f : ℂ → v506607 k} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    w292380 (fun t => w142498 (f t)) z 1 = w142498 (deriv f z) := by
  have h := hL.2.1 ℂ (v506607 k) w142498 f z 1 (w069511 k).contDiffAt hf
  rw [show (fun t => w142498 (f t)) = w142498 ∘ f from rfl, h, fderiv_apply_one_eq_deriv]
  exact (hL.2.2.2 k (f z) (deriv f z)).1

theorem w217777 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℝ} {K : Set E}
    (hK : IsCompact K) (hf : ∀ y ∈ K, ContDiffAt ℝ 2 f y) :
    ∃ c ≥ 0, ∀ y ∈ K, ∀ v, |w292380 f y v| ≤ c * ‖v‖ ^ 2 := by
  have hcont : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ f) y) K := by
    intro y hy
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) y := (hf y hy).fderiv_right (by norm_num)
    have h0 : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ f)) y := h1.fderiv_right (by norm_num)
    exact h0.continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right _ _, fun y hy v => ?_⟩
  have hD := hC y hy
  set D := fderiv ℝ (fderiv ℝ f) y
  have h1 : |D v v| ≤ ‖D‖ * ‖v‖ * ‖v‖ := by
    rw [← Real.norm_eq_abs]; exact D.le_opNorm₂ v v
  have h2 : |D (I • v) (I • v)| ≤ ‖D‖ * ‖v‖ * ‖v‖ := by
    rw [← Real.norm_eq_abs]
    have := D.le_opNorm₂ (I • v) (I • v)
    rwa [norm_smul, Complex.norm_I, one_mul] at this
  have w134881 : ‖D‖ ≤ max C 0 := hD.trans (le_max_left _ _)
  have w573381 : 0 ≤ ‖v‖ * ‖v‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  unfold w292380
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have := abs_add_le (D v v) (D (I • v) (I • v))
  have h3 : ‖D‖ * ‖v‖ * ‖v‖ ≤ max C 0 * ‖v‖ ^ 2 := by
    rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_right w134881 w573381
  have h4 : 0 ≤ max C 0 * ‖v‖ ^ 2 := mul_nonneg (le_max_right _ _) (sq_nonneg _)
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
  linarith

theorem w141854 (hL : w566298) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : E → ℝ} {K : Set E} (hK : IsCompact K) (hf : ∀ y ∈ K, ContDiffAt ℝ 2 f y) :
    ∃ c ≥ 0, ∀ g : ℂ → E, AnalyticOnNhd ℂ g (closedBall 0 1) → (∀ z ∈ closedBall (0 : ℂ) 1, g z ∈ K) →
      ∫ z in ball (0 : ℂ) 1, w292380 (fun t => f (g t)) z 1 ≤ c * ∫ z in ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2 := by
  obtain ⟨c, hc, hbound⟩ := w217777 hK hf
  refine ⟨c, hc, fun g hg w333139 => ?_⟩
  have w167635 : ∀ z ∈ ball (0 : ℂ) 1, w292380 (fun t => f (g t)) z 1 ≤ c * ‖deriv g z‖ ^ 2 := by
    intro z hz
    have hz' : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    have h := hL.2.1 ℂ E f g z 1 (hf (g z) (w333139 z hz')) (hg z hz')
    rw [show (fun t => f (g t)) = f ∘ g from rfl, h, fderiv_apply_one_eq_deriv]
    exact (le_abs_self _).trans (hbound (g z) (w333139 z hz') _)
  have hderiv : ContinuousOn (deriv g) (closedBall (0 : ℂ) 1) := hg.deriv.continuousOn
  have hR : IntegrableOn (fun z => c * ‖deriv g z‖ ^ 2) (ball (0 : ℂ) 1) := by
    have : ContinuousOn (fun z => c * ‖deriv g z‖ ^ 2) (closedBall (0 : ℂ) 1) :=
      continuousOn_const.mul (hderiv.norm.pow 2)
    exact (this.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  by_cases hint : IntegrableOn (fun z => w292380 (fun t => f (g t)) z 1) (ball (0 : ℂ) 1)
  · calc ∫ z in ball (0 : ℂ) 1, w292380 (fun t => f (g t)) z 1
        ≤ ∫ z in ball (0 : ℂ) 1, c * ‖deriv g z‖ ^ 2 := setIntegral_mono_on hint hR measurableSet_ball w167635
      _ = c * ∫ z in ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2 := integral_const_mul c _
  · rw [integral_undef hint]
    exact mul_nonneg hc (setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _)

end w439130.w772194.w967906
