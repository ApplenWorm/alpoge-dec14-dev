import P.M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex ContinuousLinearMap
open scoped ContDiff Convolution

namespace w439130.w772194.w755814

variable {n : ℕ} {ρ : v506607 n → ℝ} {f : v506607 n → ℂ}

theorem w850269 (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (y : v506607 n) :
    w553128 univ (fun x => ((ρ (y - x) : ℝ) : ℂ)) := by
  refine ⟨ofRealCLM.contDiff.comp (hρ.comp (contDiff_const.sub contDiff_id)), ?_, subset_univ _⟩
  have h1 : HasCompactSupport (fun x => ρ (y - x)) := hc.comp_homeomorph (Homeomorph.subLeft y)
  exact h1.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)

theorem w323280 (y : v506607 n) :
    (ρ ⋆[lsmul ℝ ℝ, volume] f) y = ∫ x, f x * ((ρ (y - x) : ℝ) : ℂ) := by
  rw [convolution_lsmul_swap]
  congr 1
  ext x
  rw [Complex.real_smul, mul_comm]

private theorem w280199 (hρ : ContDiff ℝ ∞ ρ) (y x w : v506607 n) :
    fderiv ℝ (fun x => ((ρ (y - x) : ℝ) : ℂ)) x w = -((fderiv ℝ ρ (y - x) w : ℝ) : ℂ) := by
  have hd : HasFDerivAt ρ (fderiv ℝ ρ (y - x)) (y - x) :=
    ((hρ.differentiable (by simp)) (y - x)).hasFDerivAt
  have hs : HasFDerivAt (fun x : v506607 n => y - x) (-ContinuousLinearMap.id ℝ (v506607 n)) x := by
    simpa using (hasFDerivAt_id (𝕜 := ℝ) x).const_sub y
  have h : HasFDerivAt (fun x => ((ρ (y - x) : ℝ) : ℂ)) _ x :=
    (ofRealCLM.hasFDerivAt (x := ρ (y - x))).comp x (hd.comp x hs)
  rw [h.fderiv]
  simp

private theorem w268854 (hf : LocallyIntegrable f volume) {g : v506607 n → ℂ}
    (hg : Continuous g) (hcg : HasCompactSupport g) : Integrable (fun x => f x * g x) := by
  simpa [smul_eq_mul] using hf.integrable_smul_right_of_hasCompactSupport hg hcg

theorem w066299 (hf : LocallyIntegrable f volume) {θ : v506607 n → ℂ} (hθ : w553128 univ θ)
    (v : v506607 n) : Integrable (fun x => f x * v809484 θ x v) := by
  have hd : Continuous (fderiv ℝ θ) := hθ.1.continuous_fderiv (by simp)
  refine w268854 hf ?_ ?_
  · unfold v809484
    fun_prop
  · exact (hθ.2.1.fderiv ℝ).comp_left
      (g := fun T : v506607 n →L[ℝ] ℂ => (T v - I * T (I • v)) / 2) (by simp)

theorem w055938 (hf : LocallyIntegrable f volume) {θ : v506607 n → ℂ} (hθ : w553128 univ θ)
    (v : v506607 n) : Integrable (fun x => f x * w117638 θ x v) := by
  have hd : Continuous (fderiv ℝ θ) := hθ.1.continuous_fderiv (by simp)
  refine w268854 hf ?_ ?_
  · unfold w117638
    fun_prop
  · exact (hθ.2.1.fderiv ℝ).comp_left
      (g := fun T : v506607 n →L[ℝ] ℂ => (T v + I * T (I • v)) / 2) (by simp)

theorem v154376 (hf : LocallyIntegrable f volume) {θ : v506607 n → ℂ} (hθ : w553128 univ θ) :
    Integrable (fun x => f x * θ x) :=
  w268854 hf hθ.1.continuous hθ.2.1

theorem w057353 (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f volume) : ContDiff ℝ ∞ (ρ ⋆[lsmul ℝ ℝ, volume] f) :=
  hc.contDiff_convolution_left (lsmul ℝ ℝ) hρ hf

private theorem w890941 (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f volume) (y w : v506607 n) :
    fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, volume] f) y w = ∫ x, f x * ((fderiv ℝ ρ (y - x) w : ℝ) : ℂ) := by
  have w653026 : ContDiff ℝ 1 ρ := hρ.of_le (by simp)
  have hI : ConvolutionExistsAt (fderiv ℝ ρ) f y ((lsmul ℝ ℝ).precompL (v506607 n)) volume :=
    (hc.fderiv ℝ).convolutionExists_left _ (hρ.continuous_fderiv (by simp)) hf y
  rw [(hc.hasFDerivAt_convolution_left (lsmul ℝ ℝ) w653026 hf y).fderiv, convolution_def,
    ContinuousLinearMap.integral_apply (show Integrable (fun t =>
      (lsmul ℝ ℝ).precompL (v506607 n) (fderiv ℝ ρ t) (f (y - t))) volume from hI)]
  simp only [precompL_apply, lsmul_apply]
  rw [← integral_sub_left_eq_self _ volume y]
  congr 1
  ext x
  rw [sub_sub_cancel, Complex.real_smul, mul_comm]

private theorem w710175 (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f volume) (y w : v506607 n) :
    Integrable (fun x => f x * ((fderiv ℝ ρ (y - x) w : ℝ) : ℂ)) := by
  have hd : Continuous (fderiv ℝ ρ) := hρ.continuous_fderiv (by simp)
  refine w268854 hf (by fun_prop) ?_
  have h1 : HasCompactSupport (fun x => fderiv ℝ ρ (y - x)) :=
    (hc.fderiv ℝ).comp_homeomorph (Homeomorph.subLeft y)
  exact h1.comp_left (g := fun T : v506607 n →L[ℝ] ℝ => ((T w : ℝ) : ℂ)) (by simp)

theorem w541798 (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f volume) (y v : v506607 n) :
    v809484 (ρ ⋆[lsmul ℝ ℝ, volume] f) y v = -∫ x, f x * v809484 (fun x => ((ρ (y - x) : ℝ) : ℂ)) x v := by
  have ha := w710175 hρ hc hf y v
  have hb := (w710175 hρ hc hf y (I • v)).const_mul I
  unfold v809484
  simp only [w280199 hρ, w890941 hρ hc hf]
  rw [← integral_const_mul, ← integral_sub ha hb, ← integral_div, ← integral_neg]
  congr 1
  ext x
  ring

theorem w989626 (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f volume) (y v : v506607 n) :
    w117638 (ρ ⋆[lsmul ℝ ℝ, volume] f) y v = -∫ x, f x * w117638 (fun x => ((ρ (y - x) : ℝ) : ℂ)) x v := by
  have ha := w710175 hρ hc hf y v
  have hb := (w710175 hρ hc hf y (I • v)).const_mul I
  unfold w117638
  simp only [w280199 hρ, w890941 hρ hc hf]
  rw [← integral_const_mul, ← integral_add ha hb, ← integral_div, ← integral_neg]
  congr 1
  ext x
  ring

theorem w078758 {r R : ℝ} (hρ : ∀ t : v506607 n, r ≤ ‖t‖ → ρ t = 0)
    (hf : ∀ x : v506607 n, R < ‖x‖ → f x = 0) (y : v506607 n) (hy : R + r < ‖y‖) :
    (ρ ⋆[lsmul ℝ ℝ, volume] f) y = 0 := by
  rw [convolution_lsmul]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : r ≤ ‖t‖
  · simp [hρ t ht]
  · have h1 : R < ‖y - t‖ := by
      have := norm_sub_norm_le y t
      linarith [not_le.mp ht]
    simp [hf _ h1]

end w439130.w772194.w755814
