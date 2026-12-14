import Mathlib
set_option autoImplicit false

noncomputable section

open Filter Topology
open scoped ContDiff

namespace w675311.w776185.w740591

variable {X B V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] {R : X × B → V} {y : X} {s : B}

theorem v804236 (h : ContDiffAt ℝ ∞ R (y, s)) (d : DifferentiableAt ℂ (fun t => R (y, t)) s) (v : B) :
    fderiv ℂ (fun t => R (y, t)) s v = fderiv ℝ R (y, s) (0, v) := by
  have h1 : HasFDerivAt (fun t => R (y, t)) ((fderiv ℝ R (y, s)).comp (ContinuousLinearMap.inr ℝ X B)) s :=
    HasFDerivAt.comp (f := fun t : B => (y, t)) s (h.differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_right y s)
  exact DFunLike.congr_fun ((d.hasFDerivAt.restrictScalars ℝ).unique h1) v

theorem w107538 (h : ContDiffAt ℝ ∞ R (y, s)) : ContDiffAt ℝ ∞ (fun z => fderiv ℝ R (z, s)) y :=
  ContDiffAt.comp (f := fun z : X => (z, s)) y (h.fderiv_right (m := ∞) (by simp)) (contDiffAt_id.prodMk contDiffAt_const)

theorem w596958 (h : ContDiffAt ℝ ∞ R (y, s)) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ q in 𝓝 (y, s), ‖R q - R (q.1, s) - fderiv ℝ R (q.1, s) (0, q.2 - s)‖ ≤ ε * ‖q.2 - s‖ := by
  have t1 : Tendsto (fun q : X × B => (q, (q.1, s))) (𝓝 (y, s)) (𝓝 ((y, s), (y, s))) :=
    (by fun_prop : Continuous fun q : X × B => (q, (q.1, s))).tendsto (y, s)
  have t2 : Tendsto (fun q : X × B => fderiv ℝ R (q.1, s)) (𝓝 (y, s)) (𝓝 (fderiv ℝ R (y, s))) :=
    (w107538 h).continuousAt.tendsto.comp (continuous_fst.tendsto (y, s))
  filter_upwards [t1.eventually ((h.hasStrictFDerivAt (by simp)).isLittleO.bound (half_pos e)),
    t2.eventually (Metric.closedBall_mem_nhds _ (half_pos e))] with q a b
  have c : q - (q.1, s) = (0, q.2 - s) := Prod.ext (sub_self _) rfl
  have d : ‖((0, q.2 - s) : X × B)‖ = ‖q.2 - s‖ := by simp [Prod.norm_def]
  have a' : ‖R q - R (q.1, s) - fderiv ℝ R (y, s) (q - (q.1, s))‖ ≤ ε / 2 * ‖q - (q.1, s)‖ := a
  rw [c, d] at a'
  have b' := (fderiv ℝ R (q.1, s) - fderiv ℝ R (y, s)).le_of_opNorm_le ((dist_eq_norm _ _).ge.trans b) (0, q.2 - s)
  rw [d, ContinuousLinearMap.sub_apply] at b'
  have f := norm_sub_le (R q - R (q.1, s) - fderiv ℝ R (y, s) (0, q.2 - s))
    (fderiv ℝ R (q.1, s) (0, q.2 - s) - fderiv ℝ R (y, s) (0, q.2 - s))
  rw [sub_sub_sub_cancel_right] at f
  linarith

end w675311.w776185.w740591
