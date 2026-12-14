import Mathlib

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff

namespace w439130.w772194.w292218

variable {H E : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [FiniteDimensional ℝ H] [CompleteSpace E] in
private theorem w883579 {F : H → ℝ → E} (hF : ContDiff ℝ 1 (Function.uncurry F)) (y : H)
    (t : ℝ) : HasFDerivAt (fun z => F z t)
      ((fderiv ℝ (Function.uncurry F) (y, t)).comp (ContinuousLinearMap.inl ℝ H ℝ)) y := by
  have h1 : HasFDerivAt (Function.uncurry F) (fderiv ℝ (Function.uncurry F) (y, t)) (y, t) :=
    (hF.differentiable one_ne_zero (y, t)).hasFDerivAt
  exact h1.comp y (hasFDerivAt_prodMk_left (𝕜 := ℝ) y t)

omit [CompleteSpace E] in
theorem w493106 {F : H → ℝ → E} (hF : ContDiff ℝ 1 (Function.uncurry F)) (a b : ℝ)
    (x : H) : HasFDerivAt (fun y => ∫ t in a..b, F y t) (∫ t in a..b, fderiv ℝ (fun y => F y t) x) x := by
  set G : H × ℝ → H →L[ℝ] E := fun p => (fderiv ℝ (Function.uncurry F) p).comp (ContinuousLinearMap.inl ℝ H ℝ)
    with w540422
  have hG : Continuous G := (hF.continuous_fderiv one_ne_zero).clm_comp continuous_const
  have hrw : (fun t => fderiv ℝ (fun y => F y t) x) = fun t => G (x, t) :=
    funext fun t => (w883579 hF x t).fderiv
  rw [hrw]
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn
    hG.continuousOn
  have hFc : ∀ y, Continuous (fun t => F y t) := fun y =>
    hF.continuous.comp (continuous_const.prodMk continuous_id)
  have w568790 : Continuous (fun t => G (x, t)) := hG.comp (continuous_const.prodMk continuous_id)
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := MeasureTheory.volume)
    (s := ball x 1) (bound := fun _ => C) (F' := fun y t => G (y, t)) (ball_mem_nhds x one_pos)
    (Eventually.of_forall fun y => (hFc y).aestronglyMeasurable) ((hFc x).intervalIntegrable a b)
    w568790.aestronglyMeasurable ?_ intervalIntegrable_const ?_
  · exact ae_of_all _ fun t ht y hy => hC (y, t) ⟨ball_subset_closedBall hy, uIoc_subset_uIcc ht⟩
  · exact ae_of_all _ fun t _ y _ => w883579 hF y t

private theorem w593569 (n : ℕ) : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : H → ℝ → E}, ContDiff ℝ ∞ (Function.uncurry F) → ∀ a b : ℝ,
      ContDiff ℝ n (fun y => ∫ t in a..b, F y t) := by
  induction n with
  | zero =>
    intro E _ _ _ F hF a b
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x =>
      (w493106 (hF.of_le (by simp)) a b x).continuousAt)
  | succ n ih =>
    intro E _ _ _ F hF a b
    have w203289 : ContDiff ℝ 1 (Function.uncurry F) := hF.of_le (by simp)
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    refine ⟨fun x => ∫ t in a..b, (fderiv ℝ (Function.uncurry F) (x, t)).comp (ContinuousLinearMap.inl ℝ H ℝ),
      ?_, fun x => ?_⟩
    · refine ih (F := fun x t => (fderiv ℝ (Function.uncurry F) (x, t)).comp (ContinuousLinearMap.inl ℝ H ℝ))
        ?_ a b
      exact (hF.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const
    · have h := w493106 w203289 a b x
      have hrw : (fun t => fderiv ℝ (fun y => F y t) x) =
          fun t => (fderiv ℝ (Function.uncurry F) (x, t)).comp (ContinuousLinearMap.inl ℝ H ℝ) :=
        funext fun t => (w883579 w203289 x t).fderiv
      rwa [hrw] at h

theorem w604100 {F : H → ℝ → E} (hF : ContDiff ℝ ∞ (Function.uncurry F)) (a b : ℝ) :
    ContDiff ℝ ∞ (fun y => ∫ t in a..b, F y t) :=
  contDiff_infty.2 fun n => w593569 n hF a b

end w439130.w772194.w292218
