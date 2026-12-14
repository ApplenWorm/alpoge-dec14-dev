import P.M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w439130.w772194.w252961

variable {n : ℕ}

private def w513322 (u : v506607 n) : (v506607 n →L[ℝ] v506607 n →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ u).comp (ContinuousLinearMap.apply ℝ (v506607 n →L[ℝ] ℝ) u)

private def w428094 : (v506607 n →L[ℝ] v506607 n →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (4 : ℝ)⁻¹ • ∑ j, (w513322 (w984732 j) + w513322 (I • w984732 j))

private theorem w180985 (f : v506607 n → ℝ) (y : v506607 n) :
    w665217 f y = w428094 (fderiv ℝ (fderiv ℝ f) y) := by
  have h : ∀ j, w292380 f y (w984732 j) = (fderiv ℝ (fderiv ℝ f) y (w984732 j) (w984732 j) +
      fderiv ℝ (fderiv ℝ f) y (I • w984732 j) (I • w984732 j)) / 4 := fun j => rfl
  simp only [w665217, h, w428094, FunLike.coe_smul, FunLike.coe_sum, FunLike.coe_add,
    Pi.smul_apply, Finset.sum_apply, Pi.add_apply, w513322, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem w884438 {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ρ : v506607 n → ℝ} (w770969 : Continuous ρ) {K : v506607 n → H} {W : Set (v506607 n)} (hW : IsOpen W)
    (hK : ContinuousOn K W) {x : v506607 n} {s : ℝ} (hx : ∀ ζ ∈ tsupport ρ, x + s • ζ ∈ W) :
    Continuous (fun ζ => ρ ζ • K (x + s • ζ)) := by
  apply continuous_of_tsupport
  intro ζ hζ
  have hζ' : ζ ∈ tsupport ρ := tsupport_smul_subset_left _ _ hζ
  apply ContinuousAt.smul w770969.continuousAt
  exact ContinuousAt.comp (f := fun ζ => x + s • ζ) (g := K)
    (hK.continuousAt (hW.mem_nhds (hx ζ hζ'))) (by fun_prop)

private theorem w625058 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {ρ : v506607 n → ℝ} (w770969 : Continuous ρ) (w354601 : HasCompactSupport ρ) {G : v506607 n → F}
    {W : Set (v506607 n)} (hW : IsOpen W) (hG : ContDiffOn ℝ 1 G W) {s δ : ℝ} {z : v506607 n} (hδ : 0 < δ)
    (hsub : ∀ x ∈ closedBall z δ, ∀ ζ ∈ tsupport ρ, x + s • ζ ∈ W) :
    HasFDerivAt (fun x => ∫ ζ, ρ ζ • G (x + s • ζ)) (∫ ζ, ρ ζ • fderiv ℝ G (z + s • ζ)) z := by
  have hKc : IsCompact (tsupport ρ) := w354601
  have hLc : IsCompact ((fun p : v506607 n × v506607 n => p.1 + s • p.2) '' (closedBall z δ ×ˢ tsupport ρ)) :=
    ((isCompact_closedBall z δ).prod hKc).image (by fun_prop)
  have w676101 : (fun p : v506607 n × v506607 n => p.1 + s • p.2) '' (closedBall z δ ×ˢ tsupport ρ) ⊆ W := by
    rintro _ ⟨⟨x, ζ⟩, ⟨hx, hζ⟩, rfl⟩
    exact hsub x hx ζ hζ
  have hG' : ContinuousOn (fderiv ℝ G) W := hG.continuousOn_fderiv_of_isOpen hW le_rfl
  obtain ⟨B, hB⟩ := hLc.exists_bound_of_continuousOn (hG'.mono w676101)
  have hdiff : ∀ y ∈ W, HasFDerivAt G (fderiv ℝ G y) y := fun y hy =>
    (((hG.differentiableOn one_ne_zero) y hy).differentiableAt (hW.mem_nhds hy)).hasFDerivAt
  have hz : ∀ ζ ∈ tsupport ρ, z + s • ζ ∈ W := fun ζ hζ => hsub z (mem_closedBall_self hδ.le) ζ hζ
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := ball z δ) (bound := fun ζ => ‖ρ ζ‖ * B)
    (F' := fun x ζ => ρ ζ • fderiv ℝ G (x + s • ζ)) (ball_mem_nhds z hδ) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [ball_mem_nhds z hδ] with x hx
    exact (w884438 w770969 hW hG.continuousOn
      (fun ζ hζ => hsub x (ball_subset_closedBall hx) ζ hζ)).aestronglyMeasurable
  · exact (w884438 w770969 hW hG.continuousOn hz).integrable_of_hasCompactSupport
      (w354601.smul_right (f' := fun ζ => G (z + s • ζ)))
  · exact (w884438 w770969 hW hG' hz).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun ζ x hx => ?_)
    rw [norm_smul]
    by_cases hζ : ζ ∈ tsupport ρ
    · exact mul_le_mul_of_nonneg_left (hB _ ⟨(x, ζ), ⟨ball_subset_closedBall hx, hζ⟩, rfl⟩) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hζ]
      simp
  · exact (w770969.integrable_of_hasCompactSupport w354601).norm.mul_const B
  · refine Filter.Eventually.of_forall (fun ζ x hx => ?_)
    by_cases hζ : ζ ∈ tsupport ρ
    · have h1 := (hdiff _ (hsub x (ball_subset_closedBall hx) ζ hζ)).comp x
        ((hasFDerivAt_id x).add_const (s • ζ))
      have h2 := h1.const_smul (ρ ζ)
      rw [ContinuousLinearMap.comp_id] at h2
      exact h2
    · have h0 : ρ ζ = 0 := image_eq_zero_of_notMem_tsupport hζ
      simp only [h0, zero_smul]
      exact hasFDerivAt_const _ _

theorem w615206 {n : ℕ} {v : v506607 n → ℝ} {U : Set (v506607 n)} (hU : IsOpen U)
    (w573381 : ∀ x ∈ U, ContDiffAt ℝ 2 v x) : ContinuousOn (w665217 v) U := by
  have w291978 : ContDiffOn ℝ 2 v U := fun x hx => (w573381 x hx).contDiffWithinAt
  have h : ContinuousOn (fderiv ℝ (fderiv ℝ v)) U :=
    (w291978.fderiv_of_isOpen hU (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hU le_rfl
  have : w665217 v = fun y => w428094 (fderiv ℝ (fderiv ℝ v) y) := funext (w180985 v)
  rw [this]
  exact w428094.continuous.comp_continuousOn h

private theorem w507294 {ρ : v506607 n → ℝ} (hρ : w163219 ρ) : HasCompactSupport ρ :=
  (isCompact_closedBall (0 : v506607 n) 1).of_isClosed_subset (isClosed_tsupport ρ)
    (hρ.2.2.1.trans ball_subset_closedBall)

theorem w502818 {n : ℕ} {ρ : v506607 n → ℝ} (hρ : w163219 ρ) {v : v506607 n → ℝ} {z : v506607 n}
    {s : ℝ} (hs : 0 < s) (w573381 : ∀ x ∈ ball z s, ContDiffAt ℝ 2 v x) :
    w665217 (w314126 ρ s v) z = w314126 ρ s (w665217 v) z := by
  have w770969 : Continuous ρ := hρ.1.continuous
  have w354601 : HasCompactSupport ρ := w507294 hρ
  obtain ⟨r', w043897, hr'⟩ := exists_lt_subset_ball (isClosed_tsupport ρ) hρ.2.2.1
  set δ := s * (1 - r') / 2 with w930953
  have hδ : 0 < δ := by
    have : 0 < 1 - r' := by linarith
    positivity
  have w175604 : ∀ x ∈ closedBall z (2 * δ), ∀ ζ ∈ tsupport ρ, x + s • ζ ∈ ball z s := by
    intro x hx ζ hζ
    have h1 : ‖ζ‖ < r' := mem_ball_zero_iff.mp (hr' hζ)
    rw [mem_closedBall, dist_eq_norm] at hx
    rw [mem_ball, dist_eq_norm]
    calc ‖x + s • ζ - z‖ = ‖(x - z) + s • ζ‖ := by congr 1; abel
      _ ≤ ‖x - z‖ + ‖s • ζ‖ := norm_add_le _ _
      _ = ‖x - z‖ + s * ‖ζ‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      _ < s := by nlinarith
  have w291978 : ContDiffOn ℝ 2 v (ball z s) := fun x hx => (w573381 x hx).contDiffWithinAt
  have hv1 : ContDiffOn ℝ 1 v (ball z s) := w291978.of_le (by norm_num)
  have w675665 : ContDiffOn ℝ 1 (fderiv ℝ v) (ball z s) := w291978.fderiv_of_isOpen isOpen_ball (by norm_num)
  have w623877 : ∀ x ∈ ball z δ,
      HasFDerivAt (w314126 ρ s v) (∫ ζ, ρ ζ • fderiv ℝ v (x + s • ζ)) x := by
    intro x hx
    refine w625058 w770969 w354601 isOpen_ball hv1 hδ (z := x) (fun x' hx' ζ hζ => w175604 x' ?_ ζ hζ)
    rw [mem_closedBall] at hx' ⊢
    have := dist_triangle x' x z
    rw [mem_ball] at hx
    linarith
  have hfd : fderiv ℝ (w314126 ρ s v) =ᶠ[𝓝 z] fun x => ∫ ζ, ρ ζ • fderiv ℝ v (x + s • ζ) := by
    filter_upwards [ball_mem_nhds z hδ] with x hx using (w623877 x hx).fderiv
  have w522194 := w625058 w770969 w354601 isOpen_ball w675665 hδ (z := z)
    (fun x' hx' ζ hζ => w175604 x' (closedBall_subset_closedBall (by linarith) hx') ζ hζ)
  have h2 : fderiv ℝ (fderiv ℝ (w314126 ρ s v)) z =
      ∫ ζ, ρ ζ • fderiv ℝ (fderiv ℝ v) (z + s • ζ) := by
    rw [hfd.fderiv_eq]
    exact w522194.fderiv
  have w750152 : ContinuousOn (fderiv ℝ (fderiv ℝ v)) (ball z s) :=
    w675665.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hint : Integrable (fun ζ => ρ ζ • fderiv ℝ (fderiv ℝ v) (z + s • ζ)) :=
    (w884438 w770969 isOpen_ball w750152
      (fun ζ hζ => w175604 z (mem_closedBall_self (by linarith)) ζ hζ)).integrable_of_hasCompactSupport
      (w354601.smul_right (f' := fun ζ => fderiv ℝ (fderiv ℝ v) (z + s • ζ)))
  rw [w180985, h2, ← w428094.integral_comp_comm hint]
  simp only [map_smul, ← w180985, smul_eq_mul]
  rfl

private theorem w230968 (g : v506607 n → ENNReal) (z : v506607 n) {s : ℝ} (hs : 0 < s) :
    volume (ball z s) * ∫⁻ ζ in ball (0 : v506607 n) 1, g (z + s • ζ) =
      volume (ball (0 : v506607 n) 1) * ∫⁻ x in ball z s, g x := by
  set T : v506607 n → v506607 n := fun ζ => z + s • ζ with w954161
  have hT : MeasurableEmbedding T :=
    ((MeasurableEquiv.smul₀ s hs.ne').trans (MeasurableEquiv.addLeft z)).measurableEmbedding
  set c := ENNReal.ofReal |(s ^ Module.finrank ℝ (v506607 n))⁻¹|
  have w428092 : Measure.map T volume = c • volume := by
    have : T = (fun x => z + x) ∘ (fun ζ => s • ζ) := rfl
    rw [this, ← Measure.map_map (measurable_const_add z) (measurable_const_smul s),
      Measure.map_addHaar_smul volume hs.ne', Measure.map_smul, (measurePreserving_add_left volume z).map_eq]
    exact (measurable_const_add z).aemeasurable
  have hpre : T ⁻¹' ball z s = ball 0 1 := by
    ext ζ
    simp only [T, mem_preimage, mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero, norm_smul,
      Real.norm_eq_abs, abs_of_pos hs]
    exact mul_lt_iff_lt_one_right hs
  have hI : ∫⁻ ζ in ball (0 : v506607 n) 1, g (z + s • ζ) = c * ∫⁻ x in ball z s, g x := by
    rw [← hpre, ← hT.lintegral_map, ← hT.restrict_map, w428092, Measure.restrict_smul, lintegral_smul_measure]
    rfl
  have hV : volume (ball (0 : v506607 n) 1) = c * volume (ball z s) := by
    rw [← hpre, ← hT.map_apply, w428092]
    rfl
  rw [hI, hV]
  ring

theorem w267422 {n : ℕ} {ρ : v506607 n → ℝ} (hρ : w163219 ρ) :
    ∃ C : ENNReal, C ≠ ⊤ ∧ ∀ (v : v506607 n → ℝ) (z : v506607 n) (s : ℝ), 0 < s →
      (∀ x ∈ ball z s, ContDiffAt ℝ 2 v x) → (∀ x ∈ ball z s, 0 ≤ w665217 v x) →
        ENNReal.ofReal (w665217 (w314126 ρ s v) z) * volume (ball z s) ≤
          C * ∫⁻ x in ball z s, ENNReal.ofReal (w665217 v x) := by
  have w770969 : Continuous ρ := hρ.1.continuous
  have w354601 : HasCompactSupport ρ := w507294 hρ
  obtain ⟨M, hM⟩ := w770969.bounded_above_of_compact_support w354601
  refine ⟨ENNReal.ofReal M * volume (ball (0 : v506607 n) 1),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne, ?_⟩
  intro v z s hs w573381 w592256
  rw [w502818 hρ hs w573381]
  have hsupp : ∀ ζ ∈ tsupport ρ, z + s • ζ ∈ ball z s := by
    intro ζ hζ
    have h1 : ζ ∈ ball (0 : v506607 n) 1 := hρ.2.2.1 hζ
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    rw [mem_ball_zero_iff] at h1
    nlinarith [norm_nonneg ζ]
  have w660186 : ∀ ζ, ρ ζ ≠ 0 → ζ ∈ ball (0 : v506607 n) 1 ∧ z + s • ζ ∈ ball z s := fun ζ hζ =>
    ⟨hρ.2.2.1 (subset_tsupport _ hζ), hsupp ζ (subset_tsupport _ hζ)⟩
  have hnn : ∀ ζ, 0 ≤ ρ ζ * w665217 v (z + s • ζ) := by
    intro ζ
    by_cases hζ : ρ ζ = 0
    · simp [hζ]
    · exact mul_nonneg (hρ.2.1 ζ) (w592256 _ (w660186 ζ hζ).2)
  have hcont : ContinuousOn (w665217 v) (ball z s) := w615206 isOpen_ball w573381
  have hint : Integrable (fun ζ => ρ ζ * w665217 v (z + s • ζ)) := by
    have := (w884438 w770969 isOpen_ball hcont hsupp).integrable_of_hasCompactSupport (μ := volume)
      (w354601.smul_right (f' := fun ζ => w665217 v (z + s • ζ)))
    simpa [smul_eq_mul] using this
  have w593734 : ENNReal.ofReal (w314126 ρ s (w665217 v) z) ≤
      ENNReal.ofReal M * ∫⁻ ζ in ball (0 : v506607 n) 1, ENNReal.ofReal (w665217 v (z + s • ζ)) := by
    rw [w314126, ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun ζ => ?_
    by_cases hζ : ρ ζ = 0
    · simp [hζ]
    · obtain ⟨h1, h2⟩ := w660186 ζ hζ
      rw [indicator_of_mem h1]
      have w646646 : 0 ≤ M := (le_abs_self _).trans ((Real.norm_eq_abs _) ▸ hM ζ) |>.trans' (hρ.2.1 ζ)
      rw [← ENNReal.ofReal_mul w646646]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (w592256 _ h2))
      exact (le_abs_self _).trans ((Real.norm_eq_abs _) ▸ hM ζ)
  calc ENNReal.ofReal (w314126 ρ s (w665217 v) z) * volume (ball z s)
      ≤ ENNReal.ofReal M * (∫⁻ ζ in ball (0 : v506607 n) 1, ENNReal.ofReal (w665217 v (z + s • ζ))) *
          volume (ball z s) := by gcongr
    _ = ENNReal.ofReal M * (volume (ball z s) *
          ∫⁻ ζ in ball (0 : v506607 n) 1, ENNReal.ofReal (w665217 v (z + s • ζ))) := by ring
    _ = ENNReal.ofReal M * volume (ball (0 : v506607 n) 1) *
          ∫⁻ x in ball z s, ENNReal.ofReal (w665217 v x) := by
      rw [w230968 (fun x => ENNReal.ofReal (w665217 v x)) z hs]
      ring

end w439130.w772194.w252961
