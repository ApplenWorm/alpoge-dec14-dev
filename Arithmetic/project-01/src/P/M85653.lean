import P.M62199

set_option autoImplicit false
noncomputable section
open Filter Topology ContinuousLinearMap
open scoped ContDiff
namespace w675311.w776185

theorem w147139 : w059941 := by
  intro n B _ _ _ D φ hD hφ w499379
  have c1 : ∀ q ∈ D, ContDiffAt ℝ ∞ φ q := fun q hq => hφ.contDiffAt (hD.mem_nhds hq)
  have d1 : ∀ q ∈ D, HasFDerivAt φ (fderiv ℝ φ q) q := fun q hq => ((c1 q hq).differentiableAt (by simp)).hasFDerivAt
  have c2 : ∀ q ∈ D, ContDiffAt ℝ ∞ (fderiv ℝ φ) q := fun q hq => (c1 q hq).fderiv_right (m := ∞) (by simp)
  have d2 : ∀ q ∈ D, HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) q) q := fun q hq => ((c2 q hq).differentiableAt (by simp)).hasFDerivAt
  let R : (E n × B →L[ℝ] E n) →L[ℝ] E n →L[ℝ] E n := (compL ℝ (E n) (E n × B) (E n)).flip (inl ℝ (E n) B)
  have g1 : ∀ q ∈ D, fderiv ℝ (fun y => φ (y, q.2)) q.1 = R (fderiv ℝ φ q) := fun q hq =>
    (HasFDerivAt.comp (f := fun y => (y, q.2)) q.1 (d1 q hq) (hasFDerivAt_prodMk_left q.1 q.2)).fderiv
  have lin : ∀ (c : ℂ) (v : B), ∀ q ∈ D, fderiv ℝ φ q (0, c • v) = c • fderiv ℝ φ q (0, v) := fun c v q hq => by
    have a := HasFDerivAt.comp (f := fun t => (q.1, t)) q.2 (d1 q hq) (hasFDerivAt_prodMk_right q.1 q.2)
    have b := a.unique ((w499379 q hq).hasFDerivAt.restrictScalars ℝ)
    have e : ∀ w, fderiv ℝ φ q (0, w) = fderiv ℂ (fun t => φ (q.1, t)) q.2 w := fun w => DFunLike.congr_fun b w
    rw [e, e, map_smul]
  refine ⟨fun q hq => ((R.contDiff.contDiffAt.comp q (c2 q hq)).contDiffWithinAt).congr g1 (g1 q hq), fun q hq => ?_⟩
  have w419095 : ∀ u w, fderiv ℝ (fderiv ℝ φ) q u w = fderiv ℝ (fderiv ℝ φ) q w u :=
    second_derivative_symmetric_of_eventually (f := φ) (by filter_upwards [hD.mem_nhds hq] using d1) (d2 q hq)
  have ap : ∀ w, HasFDerivAt (fun p => fderiv ℝ φ p w) ((apply ℝ (E n) w).comp (fderiv ℝ (fderiv ℝ φ) q)) q := fun w =>
    (apply ℝ (E n) w).hasFDerivAt.comp q (d2 q hq)
  have w492315 : ∀ (c : ℂ) (v : B) u, fderiv ℝ (fderiv ℝ φ) q u (0, c • v) = c • fderiv ℝ (fderiv ℝ φ) q u (0, v) := fun c v u => by
    have a := ((ap (0, v)).const_smul c).congr_of_eventuallyEq (f₁ := fun p => fderiv ℝ φ p (0, c • v)) (by
      filter_upwards [hD.mem_nhds hq] with p hp using lin c v p hp)
    exact DFunLike.congr_fun ((ap (0, c • v)).unique a) u
  have g2 : HasFDerivAt (fun q : E n × B => fderiv ℝ (fun y => φ (y, q.2)) q.1) (R.comp (fderiv ℝ (fderiv ℝ φ) q)) q :=
    (R.hasFDerivAt.comp q (d2 q hq)).congr_of_eventuallyEq (by filter_upwards [hD.mem_nhds hq] using g1)
  have w731638 : ∀ v, fderiv ℝ (fun y => fderiv ℝ φ (y, q.2) (0, v)) q.1 = R (fderiv ℝ (fderiv ℝ φ) q (0, v)) := fun v => by
    refine (HasFDerivAt.comp (f := fun y => (y, q.2)) q.1 (ap (0, v)) (hasFDerivAt_prodMk_left q.1 q.2)).fderiv.trans ?_
    ext1 w
    exact w419095 (w, 0) (0, v)
  let L : B →L[ℝ] E n →L[ℝ] E n := (R.comp (fderiv ℝ (fderiv ℝ φ) q)).comp (inr ℝ (E n) B)
  let L' : B →L[ℂ] E n →L[ℝ] E n :=
    { toFun := L
      map_add' := L.map_add
      map_smul' := fun c v => by
        ext1 w
        exact (w419095 (0, c • v) (w, 0)).trans ((w492315 c v (w, 0)).trans (congrArg (c • ·) (w419095 (w, 0) (0, v))))
      cont := L.cont }
  have w969539 : HasFDerivAt (fun t => fderiv ℝ (fun y => φ (y, t)) q.1) L q.2 :=
    HasFDerivAt.comp (f := fun t => (q.1, t)) q.2 g2 (hasFDerivAt_prodMk_right q.1 q.2)
  have w120277 : HasFDerivAt (fun t => fderiv ℝ (fun y => φ (y, t)) q.1) L' q.2 := hasFDerivAt_of_restrictScalars ℝ w969539 rfl
  refine ⟨w120277.differentiableAt, fun v => ⟨?_, ?_⟩⟩
  · rw [w120277.fderiv, w731638]
    rfl
  · rw [g2.fderiv, w731638]
    rfl
end w675311.w776185
