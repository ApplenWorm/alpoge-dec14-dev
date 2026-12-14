import P.M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w439130.w772194.w421913

variable {n : ℕ}

theorem w484573 {Ω : Set (v506607 n)} (w976298 : IsOpen Ω) {f : v506607 n → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    {v : v506607 n → v506607 n} (w573381 : AEStronglyMeasurable v (volume.restrict Ω)) :
    AEStronglyMeasurable (fun y => w292380 f y (v y)) (volume.restrict Ω) := by
  have h1 : ContDiffOn ℝ 1 (fun y => fderiv ℝ f y) Ω := hf.fderiv_of_isOpen w976298 (WithTop.coe_le_coe.2 le_top)
  have h2 : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ f) y) Ω := h1.continuousOn_fderiv_of_isOpen w976298 le_rfl
  have hD := h2.aestronglyMeasurable (μ := volume) w976298.measurableSet
  have hc1 : Continuous (fun p : (v506607 n →L[ℝ] v506607 n →L[ℝ] ℝ) × v506607 n => p.1 p.2 p.2) :=
    (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
  have w009678 : Continuous (fun p : (v506607 n →L[ℝ] v506607 n →L[ℝ] ℝ) × v506607 n => p.1 (I • p.2) (I • p.2)) :=
    (continuous_fst.clm_apply (continuous_snd.const_smul I)).clm_apply (continuous_snd.const_smul I)
  exact ((hc1.add w009678).div_const 4).comp_aestronglyMeasurable (hD.prodMk w573381)

theorem w736608 (j : Fin n) : ‖(w984732 j : v506607 n)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  by_cases h : i = j
  · subst h; simp [w984732]
  · simp [w984732, h]

theorem w469628 {f : v506607 n → ℝ} {y : v506607 n} (hf : DifferentiableAt ℝ f y) :
    fderiv ℝ (fun z => (f z : ℂ)) y = ofRealCLM.comp (fderiv ℝ f y) :=
  (ofRealCLM.hasFDerivAt.comp y hf.hasFDerivAt).fderiv

theorem w638556 {f : v506607 n → ℝ} {y : v506607 n} (hf : DifferentiableAt ℝ f y) (v : v506607 n) :
    ‖v809484 (fun z => (f z : ℂ)) y v‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := by
  have h1 : ‖fderiv ℝ f y v‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := (fderiv ℝ f y).le_opNorm v
  have h2 : ‖fderiv ℝ f y (I • v)‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := by
    simpa [norm_smul] using (fderiv ℝ f y).le_opNorm (I • v)
  simp only [v809484, w469628 hf, ContinuousLinearMap.comp_apply, ofRealCLM_apply]
  rw [norm_div]
  have h3 := norm_sub_le ((fderiv ℝ f y v : ℂ)) (I * (fderiv ℝ f y (I • v) : ℂ))
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real] at h3
  simp only [Complex.norm_ofNat]
  linarith

theorem w584225 {f : v506607 n → ℝ} {y : v506607 n} (hf : DifferentiableAt ℝ f y) (v : v506607 n) :
    ‖w117638 (fun z => (f z : ℂ)) y v‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := by
  have h1 : ‖fderiv ℝ f y v‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := (fderiv ℝ f y).le_opNorm v
  have h2 : ‖fderiv ℝ f y (I • v)‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := by
    simpa [norm_smul] using (fderiv ℝ f y).le_opNorm (I • v)
  simp only [w117638, w469628 hf, ContinuousLinearMap.comp_apply, ofRealCLM_apply]
  rw [norm_div]
  have h3 := norm_add_le ((fderiv ℝ f y v : ℂ)) (I * (fderiv ℝ f y (I • v) : ℂ))
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real] at h3
  simp only [Complex.norm_ofNat]
  linarith

theorem w218401 (a c : Fin n → ℂ) : ‖∑ j, a j * c j‖ ^ 2 ≤ w142498 a * w142498 c := by
  unfold w142498
  calc ‖∑ j, a j * c j‖ ^ 2 ≤ (∑ j, ‖a j‖ * ‖c j‖) ^ 2 := by
        gcongr; exact (norm_sum_le _ _).trans (by simp)
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem w563295 (a c : ℂ) : ‖a - c‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
  nlinarith [norm_sub_le a c, norm_nonneg a, norm_nonneg c, norm_nonneg (a - c), sq_nonneg (‖a‖ - ‖c‖)]

theorem w970712 (v : v506607 n) (l : Fin n) : ‖v l‖ ^ 2 ≤ w142498 v := by
  unfold w142498
  exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ l)

theorem w186386 {Ω K : Set (v506607 n)} (hK : IsCompact K)
    {f : v506607 n → ℂ} (hf : AEStronglyMeasurable f (volume.restrict Ω)) (h0 : ∀ y ∉ K, f y = 0)
    {g : v506607 n → ℝ} (hg0 : ∀ y, 0 ≤ g y) (hg : ∫⁻ y in Ω, ENNReal.ofReal (g y) ≠ ⊤) {M : ℝ}
    (hfg : ∀ y ∈ K, ‖f y‖ ≤ M * (g y + 1)) : Integrable f (volume.restrict Ω) := by
  refine ⟨hf, ?_⟩
  have hM : ∀ y, ‖f y‖ₑ ≤ ENNReal.ofReal M * (ENNReal.ofReal (g y) + K.indicator 1 y) := by
    intro y
    by_cases hy : y ∈ K
    · rw [← ofReal_norm, indicator_of_mem hy, Pi.one_apply, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (hg0 y) zero_le_one, ← ENNReal.ofReal_mul' (by linarith [hg0 y])]
      exact ENNReal.ofReal_le_ofReal (hfg y hy)
    · simp [h0 y hy]
  have w691230 : MeasurableSet K := hK.measurableSet
  calc ∫⁻ y, ‖f y‖ₑ ∂(volume.restrict Ω) ≤ ∫⁻ y in Ω, ENNReal.ofReal M *
        (ENNReal.ofReal (g y) + K.indicator 1 y) := lintegral_mono hM
    _ = ENNReal.ofReal M * ((∫⁻ y in Ω, ENNReal.ofReal (g y)) + (volume.restrict Ω) K) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_right' _ ((measurable_one.indicator w691230).aemeasurable), lintegral_indicator_one w691230]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hg.lt_top,
        (Measure.restrict_apply_le _ _).trans_lt hK.measure_lt_top⟩)

theorem w283710 {Ω K : Set (v506607 n)} (w605668 : MeasurableSet Ω) (hK : IsCompact K)
    (w099806 : K ⊆ Ω) {a c : v506607 n → ℂ} {w : v506607 n → ℝ} (ha : AEStronglyMeasurable a (volume.restrict Ω))
    (hw : ContinuousOn w Ω) (hg : ∫⁻ y in Ω, ENNReal.ofReal (‖a y‖ ^ 2 * Real.exp (-w y)) ≠ ⊤)
    (hc : ContinuousOn c Ω) (hc0 : ∀ y ∉ K, c y = 0) : Integrable (fun y => a y * c y) (volume.restrict Ω) := by
  obtain ⟨w189078, w190810⟩ := hK.exists_bound_of_continuousOn (hc.mono w099806)
  obtain ⟨w309980, w869803⟩ := hK.exists_bound_of_continuousOn ((Real.continuous_exp.comp_continuousOn hw).mono w099806)
  refine w186386 hK (ha.mul (hc.aestronglyMeasurable w605668)) (fun y hy => by simp [hc0 y hy])
    (g := fun y => ‖a y‖ ^ 2 * Real.exp (-w y)) (fun y => by positivity) hg
    (M := max w189078 0 * max w309980 1) (fun y hy => ?_)
  have h1 : ‖c y‖ ≤ max w189078 0 := (w190810 y hy).trans (le_max_left _ _)
  have h2 : Real.exp (w y) ≤ max w309980 1 := by
    have := w869803 y hy
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
    exact this.trans (le_max_left _ _)
  have h3 : ‖a y‖ ≤ ‖a y‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖a y‖ - 1), norm_nonneg (a y)]
  have h4 : ‖a y‖ ^ 2 = ‖a y‖ ^ 2 * Real.exp (-w y) * Real.exp (w y) := by
    rw [mul_assoc, ← Real.exp_add]; simp
  have hg0 : 0 ≤ ‖a y‖ ^ 2 * Real.exp (-w y) := by positivity
  have hM1 : 1 ≤ max w309980 1 := le_max_right _ _
  have w819175 : 0 ≤ max w189078 0 := le_max_right _ _
  rw [norm_mul]
  have h5 : ‖a y‖ ≤ ‖a y‖ ^ 2 * Real.exp (-w y) * max w309980 1 + 1 := by
    calc ‖a y‖ ≤ ‖a y‖ ^ 2 + 1 := h3
      _ = ‖a y‖ ^ 2 * Real.exp (-w y) * Real.exp (w y) + 1 := by rw [← h4]
      _ ≤ _ := by gcongr
  calc ‖a y‖ * ‖c y‖ ≤ (‖a y‖ ^ 2 * Real.exp (-w y) * max w309980 1 + 1) * max w189078 0 :=
        mul_le_mul h5 h1 (norm_nonneg _) (by positivity)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hM1 w819175, mul_nonneg w819175 hg0]

theorem w144641 {f : v506607 n → ℂ} {y : v506607 n} (hy : y ∉ tsupport f) :
    fderiv ℝ f y = 0 := by
  rw [notMem_tsupport_iff_eventuallyEq] at hy
  rw [hy.fderiv_eq]; simp

end w439130.w772194.w421913
