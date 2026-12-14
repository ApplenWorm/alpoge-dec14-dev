import P.M40020

open Complex Filter Topology

namespace w439130.w705092.Order

private lemma w357126 {u : ℂ → ℝ} {t : ℂ} (hu : ContDiffAt ℝ 2 u t)
    (v : ℂ) : fderiv ℝ (fderiv ℝ u) t v v = deriv (deriv fun s : ℝ => u (t + s * v)) 0 := by
  have hγ : ∀ s : ℝ, HasDerivAt (fun r : ℝ => t + (r : ℂ) * v) v s := fun s => by
    simpa using ((hasDerivAt_id s).ofReal_comp.mul_const v).const_add t
  have hlim : Tendsto (fun r : ℝ => t + (r : ℂ) * v) (𝓝 0) (𝓝 t) := by
    have := (hγ 0).continuousAt.tendsto
    simpa using this
  have hdiff : ∀ᶠ z in 𝓝 t, DifferentiableAt ℝ u z :=
    (hu.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have heq : deriv (fun s : ℝ => u (t + s * v)) =ᶠ[𝓝 0] fun s => fderiv ℝ u (t + s * v) v := by
    filter_upwards [hlim.eventually hdiff] with s hs
    exact (hs.hasFDerivAt.comp_hasDerivAt s (hγ s)).deriv
  rw [heq.deriv_eq]
  have h2 : DifferentiableAt ℝ (fderiv ℝ u) t :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h3 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) t) (t + ((0 : ℝ) : ℂ) * v) := by
    rw [Complex.ofReal_zero, zero_mul, add_zero]; exact h2.hasFDerivAt
  have h4 : HasDerivAt (fun s : ℝ => fderiv ℝ u (t + s * v)) (fderiv ℝ (fderiv ℝ u) t v) 0 :=
    h3.comp_hasDerivAt (0 : ℝ) (hγ 0)
  have h5 : HasDerivAt (fun s : ℝ => fderiv ℝ u (t + s * v) v) (fderiv ℝ (fderiv ℝ u) t v v) 0 := by
    have := h4.clm_apply (hasDerivAt_const (0 : ℝ) v)
    simpa using this
  exact h5.deriv.symm

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma w480116 {f : ℂ → H} {b : H} {t v : ℂ} {s : ℝ}
    (hf : HasDerivAt f b (t + s * v)) :
    HasDerivAt (fun r : ℝ => f (t + r * v)) (v • b) s := by
  have hγ : HasDerivAt (fun r : ℝ => t + (r : ℂ) * v) v s := by
    simpa using ((hasDerivAt_id s).ofReal_comp.mul_const v).const_add t
  have := (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hγ
  convert this using 1
  · rfl
  · simp [ContinuousLinearMap.toSpanSingleton_apply]

private lemma w754522 {f : ℂ → H} {b : H} {t v : ℂ} {s : ℝ}
    (hf : HasDerivAt f b (t + s * v)) :
    HasDerivAt (fun r : ℝ => ‖f (t + r * v)‖ ^ 2)
      (re (inner ℂ (f (t + s * v)) (v • b) + inner ℂ (v • b) (f (t + s * v)))) s := by
  have h := w480116 hf
  have h2 := reCLM.hasFDerivAt.comp_hasDerivAt s (h.inner ℂ h)
  convert h2 using 1
  · funext r; simp [inner_self_eq_norm_sq_to_K]; norm_cast
  · exact (reCLM_apply _).symm

private lemma w515808 [CompleteSpace H] {Φ : ℂ → H} {t : ℂ}
    (hΦ : AnalyticAt ℂ Φ t) (h0 : Φ t ≠ 0) (v : ℂ) :
    deriv (deriv fun s : ℝ => Real.log (‖Φ (t + s * v)‖ ^ 2)) 0 =
      (re (inner ℂ (Φ t) (v • v • deriv (deriv Φ) t) + 2 * inner ℂ (v • deriv Φ t) (v • deriv Φ t)
          + inner ℂ (v • v • deriv (deriv Φ) t) (Φ t)) * ‖Φ t‖ ^ 2
        - re (inner ℂ (Φ t) (v • deriv Φ t) + inner ℂ (v • deriv Φ t) (Φ t)) ^ 2) /
        (‖Φ t‖ ^ 2) ^ 2 := by
  have hlim : Tendsto (fun r : ℝ => t + (r : ℂ) * v) (𝓝 0) (𝓝 t) := by
    have : Continuous (fun r : ℝ => t + (r : ℂ) * v) := by fun_prop
    simpa using this.tendsto 0
  have w000881 : ∀ᶠ z in 𝓝 t, AnalyticAt ℂ Φ z ∧ Φ z ≠ 0 :=
    hΦ.eventually_analyticAt.and (hΦ.continuousAt.eventually_ne h0)
  have heq : deriv (fun s : ℝ => Real.log (‖Φ (t + s * v)‖ ^ 2)) =ᶠ[𝓝 0] fun s =>
      re (inner ℂ (Φ (t + s * v)) (v • deriv Φ (t + s * v))
        + inner ℂ (v • deriv Φ (t + s * v)) (Φ (t + s * v))) / ‖Φ (t + s * v)‖ ^ 2 := by
    filter_upwards [hlim.eventually w000881] with s hs
    exact ((w754522 hs.1.differentiableAt.hasDerivAt).log
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hs.2))).deriv
  rw [heq.deriv_eq]
  have e0 : t + ((0 : ℝ) : ℂ) * v = t := by simp
  have hd : HasDerivAt Φ (deriv Φ t) (t + ((0 : ℝ) : ℂ) * v) := by
    rw [e0]; exact hΦ.differentiableAt.hasDerivAt
  have w223204 : HasDerivAt (deriv Φ) (deriv (deriv Φ) t) (t + ((0 : ℝ) : ℂ) * v) := by
    rw [e0]; exact hΦ.deriv.differentiableAt.hasDerivAt
  have hφ := w480116 hd
  have hψ := (w480116 w223204).const_smul v
  have hnum := reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hφ.inner ℂ hψ).add (hψ.inner ℂ hφ))
  have hden := w754522 hd
  have hq := hnum.div hden (by rw [e0]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr h0))
  refine (hq.congr_of_eventuallyEq (Eventually.of_forall fun s => rfl)).deriv.trans ?_
  simp only [Complex.ofReal_zero, zero_mul, add_zero, Pi.smul_apply, Function.comp_apply,
    reCLM_apply, Pi.add_apply, add_re, two_mul]
  ring

theorem w642588 : w883807 := by
  intro H _ _ _ Φ t hΦ h0
  have hC : ContDiffAt ℝ 2 (fun w => Real.log (‖Φ w‖ ^ 2)) t :=
    ((hΦ.contDiffAt.restrict_scalars ℝ).norm_sq ℂ).log (pow_ne_zero 2 (norm_ne_zero_iff.mpr h0))
  refine ⟨hC, ?_⟩
  have h1 := w357126 hC 1
  have hI := w357126 hC I
  rw [w183201, h1, hI, w515808 hΦ h0, w515808 hΦ h0]
  set a := Φ t
  set b := deriv Φ t
  set c := deriv (deriv Φ) t
  have hba : inner ℂ b a = (starRingEnd ℂ) (inner ℂ a b) := (inner_conj_symm _ _).symm
  have hca : inner ℂ c a = (starRingEnd ℂ) (inner ℂ a c) := (inner_conj_symm _ _).symm
  have w917417 : inner ℂ b b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
  rw [norm_sub_sq (𝕜 := ℂ), norm_smul]
  simp only [one_smul, inner_smul_left, inner_smul_right, hba, hca, w917417, conj_I]
  simp only [mul_re, add_re, neg_re, I_re, I_im, conj_re, conj_im, ofReal_re, ofReal_im,
    div_re, div_im, mul_im, norm_div, norm_real, Real.norm_eq_abs, normSq_ofReal, RCLike.re_to_complex]
  simp only [Complex.re_ofNat, Complex.im_ofNat, neg_im, I_im, abs_pow, abs_norm, div_pow, mul_pow,
    Complex.sq_norm, Complex.normSq_apply]
  field_simp
  ring

end w439130.w705092.Order
