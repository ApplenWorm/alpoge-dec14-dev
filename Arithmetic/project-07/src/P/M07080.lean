module
public import P.M30731
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.Analysis.Complex.JensenFormula

@[expose] public section

open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

noncomputable section

namespace UpperHalfPlane

theorem w466599 (z : ℍ) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Real.circleAverage (fun w ↦ Real.log (w226853 z w).im) 0 r =
      Real.log z.im + Real.log (1 - r ^ 2) := by
  have hr : |r| = r := abs_of_nonneg hr₀
  have w713276 : ∀ w ∈ Metric.closedBall (0 : ℂ) |r|, (1 : ℂ) - w ≠ 0 := by
    intro w hw h
    rw [sub_eq_zero] at h
    rw [← h, Metric.mem_closedBall, dist_zero_right, norm_one, hr] at hw
    linarith
  have w825584 : Set.EqOn (fun w ↦ Real.log (w226853 z w).im)
      (fun w ↦ (Real.log z.im + Real.log (1 - r ^ 2)) - (2 : ℝ) • Real.log ‖1 - w‖)
      (Metric.sphere 0 |r|) := by
    intro w hw
    have hwb : w ∈ Metric.closedBall (0 : ℂ) |r| := Metric.sphere_subset_closedBall hw
    rw [mem_sphere_zero_iff_norm, hr] at hw
    have hw1 : ‖w‖ < 1 := hw ▸ hr₁
    have h1 : 0 < ‖1 - w‖ := norm_pos_iff.mpr (w713276 w hwb)
    have h2 : 0 < 1 - r ^ 2 := by nlinarith
    have h3 := z.im_pos
    simp only [smul_eq_mul]
    rw [w546676 z hw1, hw, Real.log_div (by positivity) (by positivity),
      Real.log_mul h3.ne' h2.ne', Real.log_pow]
    push_cast
    ring
  have hint : CircleIntegrable (fun w ↦ Real.log ‖1 - w‖) 0 r :=
    (analyticOnNhd_const.sub analyticOnNhd_id).meromorphicOn.circleIntegrable_log_norm
  have w850081 : Real.circleAverage (fun w ↦ Real.log ‖1 - w‖) 0 r = 0 := by
    rw [AnalyticOnNhd.circleAverage_log_norm_of_ne_zero (g := fun w ↦ 1 - w)
      (analyticOnNhd_const.sub analyticOnNhd_id) w713276]
    simp
  have w248352 : CircleIntegrable (fun w ↦ (2 : ℝ) • Real.log ‖1 - w‖) 0 r :=
    hint.const_smul (a := (2 : ℝ))
  rw [Real.circleAverage_congr_sphere w825584,
    Real.circleAverage_fun_sub (circleIntegrable_const _ _ _) w248352,
    Real.circleAverage_const, Real.circleAverage_fun_smul, w850081]
  simp

end UpperHalfPlane

