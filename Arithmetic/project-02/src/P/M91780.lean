import P.M03557

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w439130.w772194.w173402
open w439130.w772194.w430837
variable {n : ℕ}

private theorem w525493 {Ω : Set (v506607 n)} (w976298 : IsOpen Ω) {u : v506607 n → ℂ}
    (hu : LocallyIntegrableOn u Ω) {K : Set (v506607 n)} (hK : IsCompact K) (w099806 : K ⊆ Ω) :
    IntegrableOn (Ω.indicator u) K := by
  rw [IntegrableOn, integrable_indicator_iff w976298.measurableSet, IntegrableOn,
    Measure.restrict_restrict w976298.measurableSet, inter_eq_right.2 w099806]
  exact hu.integrableOn_compact_subset w099806 hK

private theorem w881234 {Ω : Set (v506607 n)} (w976298 : IsOpen Ω) {u : v506607 n → ℂ}
    (hu : LocallyIntegrableOn u Ω) : AEStronglyMeasurable (Ω.indicator u) volume :=
  (aestronglyMeasurable_indicator_iff w976298.measurableSet).2 hu.aestronglyMeasurable

theorem w584457 {ρ : v506607 n → ℝ} (hρ : w163219 ρ) {Ω : Set (v506607 n)}
    (w976298 : IsOpen Ω) {u : v506607 n → ℂ} (hu : LocallyIntegrableOn u Ω) {s : ℝ} (hs : 0 < s) {y : v506607 n}
    (hy : closedBall y s ⊆ Ω) : Integrable fun x => w928068 ρ s y x • Ω.indicator u x := by
  have hK := (w525493 w976298 hu (isCompact_closedBall y s) hy).continuousOn_smul
    ((w401291 hρ s).comp (Continuous.prodMk_right y)).continuousOn (isCompact_closedBall y s)
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 hK
  intro x hx
  by_contra hxb
  rw [mem_closedBall, not_le] at hxb
  exact hx (by simp [w758947 hρ hs hxb.le])

theorem w155196 {ρ : v506607 n → ℝ} (hρ : w163219 ρ) {Ω : Set (v506607 n)}
    (w976298 : IsOpen Ω) {u : v506607 n → ℂ} (hu : LocallyIntegrableOn u Ω) {s : ℝ} (hs : 0 < s)
    {φ : v506607 n → ℝ} (hφ : Continuous φ) (w398641 : HasCompactSupport φ) (w487767 : cthickening s (tsupport φ) ⊆ Ω) :
    ∫ z, φ z • w592680 ρ s (Ω.indicator u) z =
      ∫ x, (∫ z, φ z * w928068 ρ s z x) • Ω.indicator u x := by
  set K := tsupport φ
  set L := cthickening s K
  have hL : IsCompact L := w398641.isCompact.cthickening
  obtain ⟨M, hM⟩ := hφ.bounded_above_of_compact_support w398641
  obtain ⟨C, hC⟩ := w277117 hρ s
  have hg : Integrable (fun x => ‖L.indicator (Ω.indicator u) x‖) :=
    ((integrable_indicator_iff hL.measurableSet).2
      (w525493 w976298 hu hL w487767)).norm
  have hf : Integrable (K.indicator fun _ => M * C) :=
    (integrable_indicator_iff w398641.isCompact.measurableSet).2
      (integrableOn_const w398641.isCompact.measure_lt_top.ne)
  have hint : Integrable (Function.uncurry fun z x => (φ z * w928068 ρ s z x) • Ω.indicator u x)
      (volume.prod volume) := by
    refine (hf.mul_prod hg).mono' ?_ (Eventually.of_forall fun p => ?_)
    · show AEStronglyMeasurable (fun p : v506607 n × v506607 n =>
        (φ p.1 * w928068 ρ s p.1 p.2) • Ω.indicator u p.2) (volume.prod volume)
      exact (((hφ.comp continuous_fst).mul (w401291 hρ s)).aestronglyMeasurable).smul
        (w881234 w976298 hu).comp_snd
    · obtain ⟨z, x⟩ := p
      simp only [Function.uncurry_apply_pair]
      by_cases hz : z ∈ K
      · by_cases hx : dist x z < s
        · have hxL : x ∈ L := mem_cthickening_of_dist_le x z s K hz hx.le
          have h0 : 0 ≤ w928068 ρ s z x := w278070 hρ s z x
          rw [indicator_of_mem hz, indicator_of_mem hxL, norm_smul, norm_mul, Real.norm_of_nonneg h0]
          gcongr
          · exact (norm_nonneg _).trans (hM z)
          · exact hM z
          · exact hC z x
        · rw [w758947 hρ hs (not_lt.1 hx)]
          simp only [mul_zero, zero_smul, norm_zero]
          have w646646 : 0 ≤ M := (norm_nonneg _).trans (hM z)
          have w819175 : 0 ≤ C := (w278070 hρ s z z).trans (hC z z)
          exact mul_nonneg (indicator_nonneg (fun _ _ => mul_nonneg w646646 w819175) _) (norm_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport hz]
        simp only [zero_mul, zero_smul, norm_zero]
        rw [indicator_of_notMem hz, zero_mul]
  calc ∫ z, φ z • w592680 ρ s (Ω.indicator u) z
        = ∫ z, ∫ x, (φ z * w928068 ρ s z x) • Ω.indicator u x := by
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          simp only [w592680, ← integral_smul, smul_smul]
    _ = ∫ x, ∫ z, (φ z * w928068 ρ s z x) • Ω.indicator u x := integral_integral_swap hint
    _ = ∫ x, (∫ z, φ z * w928068 ρ s z x) • Ω.indicator u x := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          exact integral_smul_const _ _

private theorem w069553 {g : v506607 n → ℂ} {L : v506607 n →L[ℝ] ℂ}
    {y : v506607 n} (hg : HasFDerivAt g L y) (hL : ∀ j, L (I • w984732 j) = I * L (w984732 j)) :
    DifferentiableAt ℂ g y := by
  let L' : v506607 n →L[ℂ] ℂ := ∑ j, L (w984732 j) • ContinuousLinearMap.proj j
  have w980278 : ∀ v : v506607 n, L v = ∑ j, v j * L (w984732 j) := by
    intro v
    have w573381 : v = ∑ j, ((v j).re • w984732 j + (v j).im • (I • w984732 j)) := by
      ext k
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, w984732]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    conv_lhs => rw [w573381]
    simp only [map_sum, map_add, map_smul, hL]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.real_smul, Complex.real_smul]
    conv_rhs => rw [← Complex.re_add_im (v j)]
    ring
  have hres : L'.restrictScalars ℝ = L := by
    ext v
    simp [L', w980278 v, mul_comm]
  exact (hasFDerivAt_of_restrictScalars ℝ hg hres).differentiableAt

theorem w052025 {ρ : v506607 n → ℝ} (hρ : w163219 ρ) {Ω : Set (v506607 n)}
    (w976298 : IsOpen Ω) {u : v506607 n → ℂ} (hu : LocallyIntegrableOn u Ω)
    (w492371 : ∀ θ, w553128 Ω θ → ∀ j, ∫ y in Ω, u y * w117638 θ y (w984732 j) = 0) {s : ℝ} (hs : 0 < s)
    {y : v506607 n} (hy : closedBall y s ⊆ Ω) : DifferentiableAt ℂ (w592680 ρ s (Ω.indicator u)) y := by
  obtain ⟨δ, hδ, w616547⟩ := (isCompact_closedBall y s).exists_cthickening_subset_open w976298 hy
  rw [cthickening_closedBall hδ.le hs.le] at w616547
  set L := closedBall y (δ + s) with w842274
  have hL : IsCompact L := isCompact_closedBall y _
  have w691115 : HasCompactSupport ρ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 1) (isClosed_tsupport ρ)
      (hρ.2.2.1.trans ball_subset_closedBall)
  have w457600 : Differentiable ℝ ρ := hρ.1.differentiable (by simp)
  have w770969 : Continuous (fderiv ℝ ρ) := hρ.1.continuous_fderiv (by simp)
  obtain ⟨B, hB⟩ := w770969.bounded_above_of_compact_support (w691115.fderiv (𝕜 := ℝ))
  set c : ℝ := (s ^ (2 * n))⁻¹ with hc
  set D : v506607 n → v506607 n → v506607 n →L[ℝ] ℝ := fun w x =>
    c • (fderiv ℝ ρ (s⁻¹ • (x - w))).comp (s⁻¹ • ContinuousLinearMap.id ℝ (v506607 n)) with hD
  have w252782 : ∀ w x, HasFDerivAt (fun x => w928068 ρ s w x) (D w x) x := by
    intro w x
    exact ((w457600 _).hasFDerivAt.comp x (((hasFDerivAt_id x).sub_const w).const_smul s⁻¹)).const_mul c
  have w188873 : ∀ w x, HasFDerivAt (fun w => w928068 ρ s w x) (-D w x) w := by
    intro w x
    have := ((w457600 _).hasFDerivAt.comp w (((hasFDerivAt_id w).const_sub x).const_smul s⁻¹)).const_mul c
    convert this using 1
    · ext v
      rfl
    · ext v
      simp [hD, Pi.smul_apply]
  have w971073 : ∀ w x, s ≤ dist x w → D w x = 0 := by
    intro w x hwx
    have hnot : s⁻¹ • (x - w) ∉ tsupport ρ := by
      intro hmem
      have h1 := hρ.2.2.1 hmem
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), ← dist_eq_norm] at h1
      have : 1 ≤ s⁻¹ * dist x w := by
        rw [le_inv_mul_iff₀ hs]
        simpa using hwx
      linarith
    have : fderiv ℝ ρ (s⁻¹ • (x - w)) = 0 :=
      Function.notMem_support.1 fun h => hnot (support_fderiv_subset ℝ h)
    simp [hD, this]
  set w688233 : ℝ := |c| * (B * |s⁻¹|)
  have w348618 : ∀ w x, ‖D w x‖ ≤ w688233 := by
    intro w x
    simp only [hD]
    refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine mul_le_mul (hB _) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hB 0))
    refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  have w625572 : Integrable (fun x => ‖L.indicator (Ω.indicator u) x‖) :=
    ((integrable_indicator_iff hL.measurableSet).2
      (w525493 w976298 hu hL w616547)).norm
  have hum := w881234 w976298 hu
  have w058356 : ∀ w, Continuous fun x => D w x := by
    intro w
    exact ((w770969.comp ((continuous_id.sub continuous_const).const_smul s⁻¹)).clm_comp
      continuous_const).const_smul c
  set F' : v506607 n → v506607 n → v506607 n →L[ℝ] ℂ := fun w x => (-D w x).smulRight (Ω.indicator u x)
  have w993847 : ∀ w, AEStronglyMeasurable (F' w) volume := by
    intro w
    have hg : Continuous (Function.uncurry fun (A : v506607 n →L[ℝ] ℝ) (z : ℂ) => A.smulRight z) :=
      (ContinuousLinearMap.smulRightL ℝ (v506607 n) ℂ).continuous₂
    exact hg.comp_aestronglyMeasurable₂ (w058356 w).neg.aestronglyMeasurable hum
  have hbound : ∀ x, ∀ w ∈ ball y δ, ‖F' w x‖ ≤ w688233 * ‖L.indicator (Ω.indicator u) x‖ := by
    intro x w hw
    simp only [F', ContinuousLinearMap.norm_smulRight_apply, norm_neg]
    by_cases hx : dist x w < s
    · have hxL : x ∈ L := by
        rw [w842274, mem_closedBall]
        rw [mem_ball] at hw
        linarith [dist_triangle x w y]
      rw [indicator_of_mem hxL]
      gcongr
      exact w348618 w x
    · rw [w971073 w x (not_lt.1 hx), norm_zero, zero_mul]
      exact mul_nonneg ((norm_nonneg _).trans (w348618 w x)) (norm_nonneg _)
  have w041624 : Integrable (F' y) :=
    (w625572.const_mul w688233).mono' (w993847 y)
      (Eventually.of_forall fun x => hbound x y (mem_ball_self hδ))
  have hderiv : HasFDerivAt (w592680 ρ s (Ω.indicator u)) (∫ x, F' y x) y := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds y hδ)
      (Eventually.of_forall fun w => ?_) (w584457 hρ w976298 hu hs hy)
      (w993847 y) (Eventually.of_forall hbound) (w625572.const_mul w688233)
      (Eventually.of_forall fun x w _ => (w188873 w x).smul_const _)
    exact ((w401291 hρ s).comp (Continuous.prodMk_right w)).aestronglyMeasurable.smul hum
  refine w069553 hderiv fun j => ?_
  set θ : v506607 n → ℂ := fun x => ((w928068 ρ s y x : ℝ) : ℂ) with hθ
  have hfd : ∀ x, fderiv ℝ θ x = Complex.ofRealCLM.comp (D y x) := fun x =>
    (Complex.ofRealCLM.hasFDerivAt.comp x (w252782 y x)).fderiv
  have hsupp : tsupport θ ⊆ closedBall y s := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    by_contra hxb
    rw [mem_closedBall, not_le] at hxb
    exact hx (by simp [hθ, w758947 hρ hs hxb.le])
  have w132038 : w553128 Ω θ := by
    refine ⟨?_, IsCompact.of_isClosed_subset (isCompact_closedBall y s) (isClosed_tsupport θ) hsupp,
      hsupp.trans hy⟩
    exact Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (hρ.1.comp ((contDiff_id.sub contDiff_const).const_smul s⁻¹)))
  have hw := w492371 θ w132038 j
  rw [← integral_indicator w976298.measurableSet] at hw
  simp_rw [indicator_mul_left, w117638, hfd] at hw
  have hav : ∀ v, Integrable fun x => Ω.indicator u x * ((D y x v : ℝ) : ℂ) := by
    intro v
    refine (w041624.apply_continuousLinearMap v).neg.congr (Eventually.of_forall fun x => ?_)
    simp [F', Complex.real_smul, mul_comm]
  have w980278 : ∀ v, (∫ x, F' y x) v = -∫ x, Ω.indicator u x * ((D y x v : ℝ) : ℂ) := by
    intro v
    rw [ContinuousLinearMap.integral_apply w041624, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [F', Complex.real_smul, mul_comm]
  have hsplit : (fun x => Ω.indicator u x *
      (((Complex.ofRealCLM.comp (D y x)) (w984732 j) + I * (Complex.ofRealCLM.comp (D y x)) (I • w984732 j)) / 2)) =
      fun x => (1 / 2 : ℂ) * (Ω.indicator u x * ((D y x (w984732 j) : ℝ) : ℂ)) +
        (I / 2) * (Ω.indicator u x * ((D y x (I • w984732 j) : ℝ) : ℂ)) := by
    ext x
    simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
    ring
  rw [hsplit, integral_add ((hav _).const_mul _) ((hav _).const_mul _), integral_const_mul,
    integral_const_mul] at hw
  rw [w980278, w980278]
  linear_combination (2 * I) * hw - (∫ x, Ω.indicator u x * ((D y x (I • w984732 j) : ℝ) : ℂ)) * Complex.I_sq

end w439130.w772194.w173402
