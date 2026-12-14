import Mathlib

set_option autoImplicit false

noncomputable section

open Filter Topology Asymptotics
open scoped ContDiff

namespace w675311.w776185.w273247

variable {Y B : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem w439302 (y₀ : Y) (s : B) : Tendsto (fun q : Y × B => (q.1, s)) (𝓝 y₀ ×ˢ 𝓝 s) (𝓝 (y₀, s)) := by
  rw [← nhds_prod_eq]
  exact Continuous.tendsto' (by fun_prop) _ _ rfl

theorem w405995 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Y × B → F} {y₀ : Y} {s : B}
    (hf : ContDiffAt ℝ 1 f (y₀, s)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ q in 𝓝 y₀ ×ˢ 𝓝 s,
      ‖f q - f (q.1, s) - fderiv ℝ f (q.1, s) (0, q.2 - s)‖ ≤ ε * ‖q.2 - s‖ := by
  have h1 : HasStrictFDerivAt f (fderiv ℝ f (y₀, s)) (y₀, s) := hf.hasStrictFDerivAt (by simp)
  have h2 : ContinuousAt (fderiv ℝ f) (y₀, s) := hf.continuousAt_fderiv (by simp)
  have ht : Tendsto (fun q : Y × B => (q, (q.1, s))) (𝓝 y₀ ×ˢ 𝓝 s) (𝓝 ((y₀, s), (y₀, s))) := by
    rw [← nhds_prod_eq]
    exact Continuous.tendsto' (by fun_prop) _ _ rfl
  have h3 := ht.eventually (h1.isLittleO.def (half_pos hε))
  have h4 := (h2.tendsto.comp (w439302 y₀ s)).eventually (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [h3, h4] with q hq hq'
  have e1 : q - (q.1, s) = (0, q.2 - s) := by ext <;> simp
  have e2 : ‖((0 : Y), q.2 - s)‖ = ‖q.2 - s‖ := by simp [Prod.norm_def]
  have h5 : ‖f q - f (q.1, s) - fderiv ℝ f (y₀, s) (0, q.2 - s)‖ ≤ ε / 2 * ‖q.2 - s‖ := by
    simpa only [e1, e2] using hq
  have w911673 : ‖fderiv ℝ f (y₀, s) - fderiv ℝ f (q.1, s)‖ ≤ ε / 2 := by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact le_of_lt hq'
  have h7 : ‖(fderiv ℝ f (y₀, s) - fderiv ℝ f (q.1, s)) (0, q.2 - s)‖ ≤ ε / 2 * ‖q.2 - s‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [e2]
    exact mul_le_mul_of_nonneg_right w911673 (norm_nonneg _)
  have w694113 : f q - f (q.1, s) - fderiv ℝ f (q.1, s) (0, q.2 - s) =
      (f q - f (q.1, s) - fderiv ℝ f (y₀, s) (0, q.2 - s)) +
        (fderiv ℝ f (y₀, s) - fderiv ℝ f (q.1, s)) (0, q.2 - s) := by
    rw [ContinuousLinearMap.sub_apply]
    abel
  rw [w694113]
  refine (norm_add_le _ _).trans ?_
  linarith

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

omit [NormedAlgebra ℝ R] [CompleteSpace R] in
theorem w684407 {A P : R} (hu : IsUnit A) (h : P * A = 1) : Ring.inverse A = P := by
  calc Ring.inverse A = P * A * Ring.inverse A := by rw [h, one_mul]
    _ = P := by rw [mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]

theorem w066648 {A : Y → R} {p : Y} (hA : DifferentiableAt ℝ A p) (hu : IsUnit (A p)) (J : R) (w : Y) {P X : R}
    (hP : P * A p = 1) (hX : X * A p = fderiv ℝ A p w) :
    fderiv ℝ (fun q => Ring.inverse (A q) * J * A q) p w = P * (J * X - X * J) * A p := by
  have hPe := w684407 hu hP
  have hr : A p * P = 1 := by rw [← hPe, Ring.mul_inverse_cancel _ hu]
  obtain ⟨a, ha⟩ := hu
  have hi : ((a⁻¹ : Rˣ) : R) = P := by rw [← hPe, ← ha, Ring.inverse_unit]
  have h0 := hasFDerivAt_ringInverse (𝕜 := ℝ) a
  rw [ha, hi] at h0
  have h1 := h0.comp p hA.hasFDerivAt
  have h2 := (h1.mul_const' J).mul' hA.hasFDerivAt
  have h3 : fderiv ℝ (fun q => Ring.inverse (A q) * J * A q) p = _ := h2.fderiv
  rw [h3]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.mulLeftRight_apply, Function.comp_apply, smul_eq_mul,
    op_smul_eq_mul, hPe, ← hX]
  have e : P * (X * A p) * P = P * X := by rw [mul_assoc, mul_assoc, hr, mul_one]
  rw [e]
  noncomm_ring

theorem w515402 {A : Y × B → R} {D : Set (Y × B)} (hD : IsOpen D) (hA : ContDiffOn ℝ ∞ A D)
    (hu : ∀ q ∈ D, IsUnit (A q)) (J : R) {y₀ : Y} {s : B} (h0 : (y₀, s) ∈ D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 y₀ ×ˢ 𝓝 s, q ∈ D ∧ (q.1, s) ∈ D ∧ ∀ P P' X : R, P * A q = 1 → P' * A (q.1, s) = 1 →
      X * A (q.1, s) = fderiv ℝ A (q.1, s) (0, q.2 - s) →
        ‖P * J * A q - P' * J * A (q.1, s) - P' * (J * X - X * J) * A (q.1, s)‖ ≤ ε * ‖q.2 - s‖ := by
  have hA1 : ContDiffAt ℝ 1 A (y₀, s) := (hA.contDiffAt (hD.mem_nhds h0)).of_le (by exact_mod_cast le_top)
  have hi : ContDiffAt ℝ 1 (fun q => Ring.inverse (A q)) (y₀, s) := by
    obtain ⟨a, ha⟩ := hu _ h0
    have h1 : ContDiffAt ℝ 1 (Ring.inverse : R → R) (A (y₀, s)) := ha ▸ contDiffAt_ringInverse ℝ a
    exact h1.comp (y₀, s) hA1
  have hF : ContDiffAt ℝ 1 (fun q => Ring.inverse (A q) * J * A q) (y₀, s) := (hi.mul contDiffAt_const).mul hA1
  have h1 : ∀ᶠ q in 𝓝 y₀ ×ˢ 𝓝 s, q ∈ D := by
    rw [← nhds_prod_eq]
    exact hD.mem_nhds h0
  have h2 : ∀ᶠ q in 𝓝 y₀ ×ˢ 𝓝 s, (q.1, s) ∈ D := (w439302 y₀ s).eventually (hD.mem_nhds h0)
  filter_upwards [h1, h2, w405995 hF hε] with q hq hq' hb
  refine ⟨hq, hq', fun P P' X hP hP' hX => ?_⟩
  have hd : DifferentiableAt ℝ A (q.1, s) := (hA.contDiffAt (hD.mem_nhds hq')).differentiableAt (by simp)
  rw [w066648 hd (hu _ hq') J _ hP' hX, w684407 (hu _ hq) hP, w684407 (hu _ hq') hP'] at hb
  exact hb

end w675311.w776185.w273247
