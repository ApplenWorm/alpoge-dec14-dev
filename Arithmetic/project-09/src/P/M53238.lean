import P.M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w439130.w772194.w855951

variable {n : ℕ}

private lemma v157335 {u : ℂ} (hu : ‖u‖ = 1) :
    MeasurePreserving (fun ζ : v506607 n => u • ζ) := by
  have h1 : MeasurePreserving (fun z : ℂ => u * z) := by
    let c : Circle := ⟨u, by simpa [Submonoid.unitSphere, mem_sphere_zero_iff_norm] using hu⟩
    convert LinearIsometryEquiv.measurePreserving (rotation c) using 1
    ext z
    rw [rotation_apply]
  exact measurePreserving_pi (fun _ => volume) (fun _ => volume) (fun _ => h1)

private lemma w805125 {u : ℂ} (hu : ‖u‖ = 1) :
    MeasurableEmbedding (fun ζ : v506607 n => u • ζ) :=
  (Homeomorph.smulOfNeZero u (by rintro rfl; simp at hu)).isClosedEmbedding.measurableEmbedding

private lemma w366145 {u : ℂ} (hu : ‖u‖ = 1) (G : v506607 n → ENNReal) :
    ∫⁻ ζ, G (u • ζ) = ∫⁻ ζ, G ζ :=
  (v157335 hu).lintegral_comp_emb (w805125 hu) G

private lemma w746030 {ρ : v506607 n → ℝ} (hρ : w163219 ρ) {u : ℂ} (hu : ‖u‖ = 1)
    (F : v506607 n → ℝ) : ∫ ζ, ρ ζ * F (u • ζ) = ∫ ζ, ρ ζ * F ζ := by
  rw [← (v157335 hu).integral_comp (w805125 hu) (fun ζ => ρ ζ * F ζ)]
  congr 1
  ext ζ
  rw [hρ.2.2.2.2 u ζ hu]

private lemma w799615 {Y : Type*} [TopologicalSpace Y] {ρ G : Y → ℝ}
    (w770969 : Continuous ρ) (hG : ∀ p ∈ tsupport ρ, ContinuousAt G p) : Continuous fun p => ρ p * G p := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p ∈ tsupport ρ
  · exact w770969.continuousAt.mul (hG p hp)
  · have h1 : ∀ᶠ x in 𝓝 p, ρ x = 0 := notMem_tsupport_iff_eventuallyEq.1 hp
    have h2 : (fun _ => (0 : ℝ)) =ᶠ[𝓝 p] fun x => ρ x * G x := h1.mono fun x hx => by simp [hx]
    exact continuousAt_const.congr h2

open scoped ComplexOrder in
private lemma w260544 (hL : w566298) {v : v506607 n → ℝ} {x : v506607 n}
    (w573381 : ContDiffAt ℝ 2 v x) (hpos : ∀ u, 0 ≤ w292380 v x u) (w : v506607 n) :
    w292380 v x w ≤ w665217 v x * w142498 w := by
  obtain ⟨H, hH, hq⟩ := hL.1 n v x w573381
  have w842435 : ∀ w, 0 ≤ (star w ⬝ᵥ H.mulVec w).re := fun w => by rw [← hq]; exact hpos w
  have w592256 : w665217 v x = ∑ j, (H j j).re := by
    simp only [w665217, hq]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [w984732, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hq, w592256]
  have w572634 : H.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.2 ⟨hH, fun w => ?_⟩
    refine Complex.nonneg_iff.2 ⟨w842435 w, ?_⟩
    exact (Complex.conj_eq_iff_im.1 (hH.star_dotProduct_mulVec_comm w w)).symm
  obtain ⟨m, a, w627908⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 w572634
  subst w627908
  have e1 : star w ⬝ᵥ (∑ i, Matrix.vecMulVec (a i) (star (a i))).mulVec w =
      ∑ i, (star (a i) ⬝ᵥ w) * star (star (a i) ⬝ᵥ w) := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul]
    congr 1
    simp [dotProduct, mul_comm]
  have w694113 : ∀ c : ℂ, (c * star c).re = ‖c‖ ^ 2 := fun c => by
    rw [show star c = (starRingEnd ℂ) c from rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  have e2 : ∀ j, ((∑ i, Matrix.vecMulVec (a i) (star (a i))) j j).re = ∑ i, ‖a i j‖ ^ 2 := by
    intro j
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, Complex.re_sum, w694113]
  have hcs : ∀ i, ‖star (a i) ⬝ᵥ w‖ ^ 2 ≤ (∑ j, ‖a i j‖ ^ 2) * w142498 w := by
    intro i
    have h1 : ‖star (a i) ⬝ᵥ w‖ ≤ ∑ j, ‖a i j‖ * ‖w j‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
      rw [norm_mul, Pi.star_apply, norm_star]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖a i j‖) (fun j => ‖w j‖)
    calc ‖star (a i) ⬝ᵥ w‖ ^ 2 ≤ (∑ j, ‖a i j‖ * ‖w j‖) ^ 2 := by gcongr
      _ ≤ _ := h2
  rw [e1, Complex.re_sum]
  simp_rw [e2, w694113]
  rw [Finset.sum_comm, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => hcs i

private lemma w439985 (hL : w566298) (hG : w010338) :
    IntegrableOn (fun z : ℂ => -Real.log ‖z‖) (ball 0 1) ∧
      ∫ z in ball (0 : ℂ) 1, -Real.log ‖z‖ = Real.pi / 2 := by
  let g : ℂ → v506607 1 := fun t _ => t
  have w977443 : g = ⇑(ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℂ ℂ) := rfl
  have hgA : ∀ t, AnalyticAt ℂ g t := fun t => by rw [w977443]; exact ContinuousLinearMap.analyticAt _ t
  have hg' : ∀ t, fderiv ℂ g t 1 = fun _ => 1 := fun t => by rw [w977443, ContinuousLinearMap.fderiv]; rfl
  have w939040 : ContDiff ℝ 2 g := contDiff_pi.2 fun _ => contDiff_id
  have w654061 : ContDiff ℝ 2 (w142498 : v506607 1 → ℝ) := by
    unfold w142498
    exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
  have hu : ∀ t, (w142498 ∘ g) t = ‖t‖ ^ 2 := fun t => by simp [w142498, g]
  have w052155 : ∀ t, w292380 (w142498 ∘ g) t 1 = 1 := fun t => by
    rw [hL.2.1 ℂ (v506607 1) w142498 g t 1 w654061.contDiffAt (hgA t), hg' t, (hL.2.2.2 1 (g t) _).1]
    simp [w142498]
  have w513829 := hG.1 (w142498 ∘ g) fun z _ => (w654061.comp w939040).contDiffAt
  have hca : Real.circleAverage (w142498 ∘ g) 0 1 = 1 := by
    refine Real.circleAverage_const_on_circle fun z hz => ?_
    rw [hu]
    simp only [abs_one, mem_sphere_zero_iff_norm] at hz
    simp [hz]
  have h0 : (w142498 ∘ g) 0 = 0 := by rw [hu]; simp
  simp only [w052155, mul_one, hca, h0, sub_zero] at w513829
  have w713276 : ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * -Real.log ‖z‖ ≠ 0 := by rw [← w513829]; norm_num
  have hint := Integrable.of_integral_ne_zero w713276
  rw [integral_const_mul] at w513829
  refine ⟨?_, ?_⟩
  · have := hint.const_mul (Real.pi / 2)
    refine this.congr (ae_of_all _ fun z => ?_)
    field_simp
  · field_simp at w513829 ⊢
    linarith

private lemma w076078 {v : v506607 n → ℝ} {U : Set (v506607 n)} (hU : IsOpen U)
    (w573381 : ∀ x ∈ U, ContDiffAt ℝ 2 v x) (w : v506607 n) : ContinuousOn (fun x => w292380 v x w) U := by
  have h2 : ContDiffOn ℝ 2 v U := fun x hx => (w573381 x hx).contDiffWithinAt
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ v) U := h2.fderiv_of_isOpen hU (by norm_num)
  have h0 : ContinuousOn (fderiv ℝ (fderiv ℝ v)) U := h1.continuousOn_fderiv_of_isOpen hU le_rfl
  unfold w292380
  exact (((h0.clm_apply continuousOn_const).clm_apply continuousOn_const).add
    ((h0.clm_apply continuousOn_const).clm_apply continuousOn_const)).div_const 4

private lemma w044193 (v : v506607 n → ℝ) (w : v506607 n) : Measurable fun x => w292380 v x w := by
  unfold w292380
  exact ((((measurable_fderiv_apply_const ℝ (fderiv ℝ v) w).apply_continuousLinearMap w)).add
    ((measurable_fderiv_apply_const ℝ (fderiv ℝ v) (I • w)).apply_continuousLinearMap (I • w))).div_const 4

private lemma w785276 (hL : w566298) (hG : w010338) {v : v506607 n → ℝ} {y ζ : v506607 n}
    {s : ℝ} (hs : 0 < s) (w573381 : ∀ z ∈ ball y s, ContDiffAt ℝ 2 v z) (hζ : ζ ∈ ball (0 : v506607 n) 1) :
    Real.circleAverage (fun t : ℂ => v (y + t • (s • ζ))) 0 1 - v y =
      ∫ t in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖t‖) * w292380 v (y + t • (s • ζ)) (s • ζ) := by
  set g : ℂ → v506607 n := fun t => y + t • (s • ζ) with hg
  have hgd : ∀ t, HasFDerivAt g ((ContinuousLinearMap.id ℂ ℂ).smulRight (s • ζ)) t := fun t =>
    ((hasFDerivAt_id t).smul_const (s • ζ)).const_add y
  have hgA : ∀ t, AnalyticAt ℂ g t := fun t => by
    rw [hg]
    exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hg' : ∀ t, fderiv ℂ g t 1 = s • ζ := fun t => by rw [(hgd t).fderiv]; simp
  have hmem : ∀ t ∈ closedBall (0 : ℂ) 1, g t ∈ ball y s := by
    intro t ht
    rw [hg, mem_ball, dist_self_add_left, norm_smul, norm_smul, Real.norm_of_nonneg hs.le]
    rw [mem_closedBall, dist_zero_right] at ht
    rw [mem_ball, dist_zero_right] at hζ
    calc ‖t‖ * (s * ‖ζ‖) ≤ 1 * (s * ‖ζ‖) := by gcongr
      _ < s := by rw [one_mul]; exact mul_lt_of_lt_one_right hs hζ
  have w173606 : ∀ t ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (v ∘ g) t := fun t ht =>
    (w573381 _ (hmem t ht)).comp t ((hgA t).contDiffAt.restrict_scalars ℝ)
  have h := hG.1 (v ∘ g) w173606
  have h0 : (v ∘ g) 0 = v y := by simp [hg]
  rw [h0] at h
  refine h.trans (setIntegral_congr_fun measurableSet_ball fun t ht => ?_)
  rw [hL.2.1 ℂ (v506607 n) v g t 1 (w573381 _ (hmem t (ball_subset_closedBall ht))) (hgA t), hg' t]

private lemma w586297 {ρ : v506607 n → ℝ} (hρ : w163219 ρ) {v : v506607 n → ℝ} {y : v506607 n} {s : ℝ}
    (hs : 0 < s) (w573381 : ContinuousOn v (ball y s)) :
    Integrable (fun ζ => ρ ζ * (Real.circleAverage (fun t : ℂ => v (y + t • (s • ζ))) 0 1 - v y)) ∧
    w314126 ρ s v y - v y =
      ∫ ζ, ρ ζ * (Real.circleAverage (fun t : ℂ => v (y + t • (s • ζ))) 0 1 - v y) := by
  have w770969 : Continuous ρ := hρ.1.continuous
  have hsupp : tsupport ρ ⊆ ball (0 : v506607 n) 1 := hρ.2.2.1
  have w354601 : HasCompactSupport ρ :=
    (isCompact_closedBall (0 : v506607 n) 1).of_isClosed_subset (isClosed_tsupport ρ)
      (hsupp.trans ball_subset_closedBall)
  have hmem : ∀ ζ ∈ ball (0 : v506607 n) 1, ∀ t : ℂ, ‖t‖ = 1 → y + t • (s • ζ) ∈ ball y s := by
    intro ζ hζ t ht
    rw [mem_ball, dist_self_add_left, norm_smul, norm_smul, Real.norm_of_nonneg hs.le, ht, one_mul]
    rw [mem_ball, dist_zero_right] at hζ
    exact mul_lt_of_lt_one_right hs hζ
  have w247375 : ∀ z ∈ ball y s, ContinuousAt v z := fun z hz => w573381.continuousAt (isOpen_ball.mem_nhds hz)
  set Φ : ℝ × v506607 n → ℝ := fun p => ρ p.2 * (v (y + circleMap 0 1 p.1 • (s • p.2)) - v y) with hΦ
  have w140745 : Continuous Φ := by
    refine w799615 (Y := ℝ × v506607 n) (ρ := fun p => ρ p.2)
      (G := fun p => v (y + circleMap 0 1 p.1 • (s • p.2)) - v y) (w770969.comp continuous_snd) fun p hp => ?_
    have hp2 : p.2 ∈ ball (0 : v506607 n) 1 := hsupp (tsupport_comp_subset_preimage ρ continuous_snd hp)
    have w167635 := hmem p.2 hp2 (circleMap 0 1 p.1) (by simp)
    refine ContinuousAt.sub ?_ continuousAt_const
    exact ContinuousAt.comp (f := fun p : ℝ × v506607 n => y + circleMap 0 1 p.1 • (s • p.2))
      (w247375 _ w167635) (by fun_prop)
  have w207647 : Integrable Φ ((volume.restrict (Ioc 0 (2 * Real.pi))).prod volume) := by
    have h1 : IntegrableOn Φ (Icc 0 (2 * Real.pi) ×ˢ tsupport ρ) (volume.prod volume) :=
      w140745.continuousOn.integrableOn_compact (isCompact_Icc.prod w354601)
    have h2 : IntegrableOn Φ (Ioc 0 (2 * Real.pi) ×ˢ univ) (volume.prod volume) := by
      refine h1.of_forall_sdiff_eq_zero (measurableSet_Ioc.prod MeasurableSet.univ) fun p hp => ?_
      have hp1 : p.1 ∈ Icc 0 (2 * Real.pi) := Ioc_subset_Icc_self hp.1.1
      have hp2 : p.2 ∉ tsupport ρ := fun h => hp.2 ⟨hp1, h⟩
      simp [hΦ, image_eq_zero_of_notMem_tsupport hp2]
    have hm : (volume.restrict (Ioc 0 (2 * Real.pi))).prod (volume : Measure (v506607 n)) =
        (volume.prod volume).restrict (Ioc 0 (2 * Real.pi) ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hm]
    exact h2
  have hθ : ∀ θ : ℝ, ∫ ζ, Φ (θ, ζ) = w314126 ρ s v y - v y := by
    intro θ
    have hu : ‖circleMap 0 1 θ‖ = 1 := by simp
    have w836948 := w746030 hρ hu (fun ζ => v (y + s • ζ) - v y)
    have w890153 : ∀ ζ : v506607 n, circleMap 0 1 θ • (s • ζ) = s • (circleMap 0 1 θ • ζ) := fun ζ =>
      smul_comm _ _ _
    simp only [hΦ, w890153]
    rw [w836948]
    have hi1 : Integrable fun ζ => ρ ζ * v (y + s • ζ) := by
      refine Continuous.integrable_of_hasCompactSupport ?_ (w354601.mul_right)
      refine w799615 w770969 fun ζ hζ => ?_
      have := hmem ζ (hsupp hζ) 1 (by simp)
      rw [one_smul] at this
      exact ContinuousAt.comp (f := fun ζ : v506607 n => y + s • ζ) (w247375 _ this) (by fun_prop)
    have w264240 : Integrable fun ζ => ρ ζ * v y :=
      (w770969.integrable_of_hasCompactSupport w354601).mul_const _
    simp only [mul_sub]
    rw [integral_sub hi1 w264240, integral_mul_const, hρ.2.2.2.1, one_mul]
    rfl
  have hζ : ∀ ζ, ∫ θ in Ioc 0 (2 * Real.pi), Φ (θ, ζ) =
      2 * Real.pi * (ρ ζ * (Real.circleAverage (fun t : ℂ => v (y + t • (s • ζ))) 0 1 - v y)) := by
    intro ζ
    by_cases h : ρ ζ = 0
    · simp [hΦ, h]
    have hζ1 := hsupp (subset_tsupport _ h)
    have hfc : Continuous fun θ : ℝ => v (y + circleMap 0 1 θ • (s • ζ)) := by
      refine continuous_iff_continuousAt.2 fun θ => ?_
      have w070237 := hmem ζ hζ1 (circleMap 0 1 θ) (by simp)
      exact ContinuousAt.comp (f := fun θ : ℝ => y + circleMap 0 1 θ • (s • ζ)) (w247375 _ w070237) (by fun_prop)
    have hfi : IntegrableOn (fun θ : ℝ => v (y + circleMap 0 1 θ • (s • ζ))) (Ioc 0 (2 * Real.pi)) :=
      hfc.integrableOn_Ioc
    simp only [hΦ]
    rw [integral_const_mul, integral_sub hfi (integrable_const _), setIntegral_const,
      Real.circleAverage_def, intervalIntegral.integral_of_le (by positivity)]
    rw [Real.volume_real_Ioc_of_le (by positivity), sub_zero]
    simp only [smul_eq_mul]
    field_simp
  refine ⟨?_, ?_⟩
  · have := (w207647.integral_prod_right).const_mul (2 * Real.pi)⁻¹
    refine this.congr (ae_of_all _ fun ζ => ?_)
    simp only
    rw [hζ ζ]
    field_simp
  · have w221939 := integral_integral_swap (f := fun θ ζ => Φ (θ, ζ)) w207647
    simp only [hθ, hζ, integral_const_mul, setIntegral_const] at w221939
    rw [Real.volume_real_Ioc_of_le (by positivity), sub_zero, smul_eq_mul] at w221939
    field_simp at w221939
    linarith

private lemma w151296 {F : v506607 n → ENNReal} (hF : Measurable F) (y : v506607 n) {a : ℝ}
    (ha : 0 < a) : ∫⁻ ζ in ball (0 : v506607 n) 1, F (y + a • ζ) =
      ENNReal.ofReal ((a ^ Module.finrank ℝ (v506607 n))⁻¹) * ∫⁻ x in ball y a, F x := by
  have hd : ∀ ζ : v506607 n, y + a • ζ ∈ ball y a ↔ ζ ∈ ball (0 : v506607 n) 1 := by
    intro ζ
    rw [mem_ball, mem_ball, dist_self_add_left, dist_zero_right, norm_smul, Real.norm_of_nonneg ha.le]
    constructor
    · intro h; nlinarith [norm_nonneg ζ]
    · intro h; nlinarith [norm_nonneg ζ]
  have hmeas : Measurable fun x => (ball y a).indicator F (y + x) :=
    (hF.indicator measurableSet_ball).comp (measurable_const_add y)
  calc ∫⁻ ζ in ball (0 : v506607 n) 1, F (y + a • ζ)
      = ∫⁻ ζ, (fun x => (ball y a).indicator F (y + x)) (a • ζ) := by
        rw [← lintegral_indicator measurableSet_ball]
        refine lintegral_congr fun ζ => ?_
        by_cases h : ζ ∈ ball (0 : v506607 n) 1
        · simp [indicator_of_mem h, indicator_of_mem ((hd ζ).2 h)]
        · simp [indicator_of_notMem h, indicator_of_notMem (mt (hd ζ).1 h)]
    _ = ∫⁻ x, (ball y a).indicator F (y + x) ∂(Measure.map (fun ζ => a • ζ) volume) := by
        rw [lintegral_map hmeas (measurable_const_smul a)]
    _ = _ := by
        rw [Measure.map_addHaar_smul volume ha.ne', lintegral_smul_measure,
          lintegral_add_left_eq_self (fun x => (ball y a).indicator F x) y,
          lintegral_indicator measurableSet_ball, abs_of_pos (inv_pos.2 (pow_pos ha _)), smul_eq_mul]

theorem w279300 (hL : w566298) (hG : w010338) {n : ℕ} {ρ : v506607 n → ℝ} (hρ : w163219 ρ) :
    ∃ C : ℝ, ∀ (v : v506607 n → ℝ) (y : v506607 n) (s M : ℝ), 0 < s → 0 ≤ M →
      (∀ z ∈ ball y s, ContDiffAt ℝ 2 v z) → (∀ z ∈ ball y s, ∀ u, 0 ≤ w292380 v z u) →
      (∀ τ ∈ Ioc (0 : ℝ) s, ∫⁻ z in ball y τ, ENNReal.ofReal (w665217 v z) ≤
        ENNReal.ofReal M * volume (ball y τ)) →
      w314126 ρ s v y - v y ≤ C * s ^ 2 * M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, fun v y s M _ _ _ _ _ => ?_⟩
    have h : ∀ ζ : v506607 0, ρ ζ * v (y + s • ζ) = ρ ζ * v y := fun ζ => by
      rw [Subsingleton.elim (y + s • ζ) y]
    simp only [w314126, h, integral_mul_const, hρ.2.2.2.1, one_mul]
    simp
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have w770969 : Continuous ρ := hρ.1.continuous
  have w354601 : HasCompactSupport ρ :=
    (isCompact_closedBall (0 : v506607 n) 1).of_isClosed_subset (isClosed_tsupport ρ)
      (hρ.2.2.1.trans ball_subset_closedBall)
  obtain ⟨K, hK⟩ : ∃ K, ∀ ζ, ρ ζ ≤ K := by
    obtain ⟨K, hK⟩ := w770969.bddAbove_range_of_hasCompactSupport w354601
    exact ⟨K, fun ζ => hK ⟨ζ, rfl⟩⟩
  have hK0 : 0 ≤ K := (hρ.2.1 0).trans (hK 0)
  obtain ⟨w411439, w463900⟩ := w439985 hL hG
  set V₁ := (volume (ball (0 : v506607 n) 1)).toReal with hV₁
  have w560572 : ENNReal.ofReal V₁ = volume (ball (0 : v506607 n) 1) :=
    ENNReal.ofReal_toReal measure_ball_lt_top.ne
  refine ⟨n * K * V₁, fun v y s M hs hM w573381 w052155 w749115 => ?_⟩
  have hvc : ContinuousOn v (ball y s) := fun z hz => (w573381 z hz).continuousAt.continuousWithinAt
  obtain ⟨hint, heq⟩ := w586297 hρ hs hvc
  set J : v506607 n → ℝ := fun ζ =>
    ∫ t in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖t‖) * w292380 v (y + t • (s • ζ)) (s • ζ) with w513829
  set f : v506607 n → ℝ := fun ζ => ρ ζ * (Real.circleAverage (fun t : ℂ => v (y + t • (s • ζ))) 0 1 - v y)
    with hf
  have hsupp : ∀ ζ, ρ ζ ≠ 0 → ζ ∈ ball (0 : v506607 n) 1 := fun ζ h => hρ.2.2.1 (subset_tsupport _ h)
  have hmem : ∀ ζ ∈ ball (0 : v506607 n) 1, ∀ t ∈ closedBall (0 : ℂ) 1, y + t • (s • ζ) ∈ ball y s := by
    intro ζ hζ t ht
    rw [mem_ball, dist_self_add_left, norm_smul, norm_smul, Real.norm_of_nonneg hs.le]
    rw [mem_closedBall, dist_zero_right] at ht
    rw [mem_ball, dist_zero_right] at hζ
    calc ‖t‖ * (s * ‖ζ‖) ≤ 1 * (s * ‖ζ‖) := by gcongr
      _ < s := by rw [one_mul]; exact mul_lt_of_lt_one_right hs hζ
  have w411111 : ∀ ζ, f ζ = ρ ζ * J ζ := fun ζ => by
    by_cases h : ρ ζ = 0
    · simp [hf, h]
    · simp only [hf, w513829]
      rw [w785276 hL hG hs w573381 (hsupp ζ h)]
  have w592256 : ∀ ζ ∈ ball (0 : v506607 n) 1, ∀ t ∈ ball (0 : ℂ) 1,
      w292380 v (y + t • (s • ζ)) (s • ζ) ≤ w665217 v (y + t • (s • ζ)) * (s ^ 2 * n) := by
    intro ζ hζ t ht
    have hx := hmem ζ hζ t (ball_subset_closedBall ht)
    refine (w260544 hL (w573381 _ hx) (w052155 _ hx) _).trans ?_
    have w627932 : 0 ≤ w665217 v (y + t • (s • ζ)) :=
      Finset.sum_nonneg fun j _ => w052155 _ hx _
    refine mul_le_mul_of_nonneg_left ?_ w627932
    have hζ' : ‖ζ‖ < 1 := by simpa using hζ
    simp only [w142498, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hs.le]
    calc ∑ j, (s * ‖ζ j‖) ^ 2 ≤ ∑ _j : Fin n, s ^ 2 := Finset.sum_le_sum fun j _ => by
          have h1 := (norm_le_pi_norm ζ j).trans hζ'.le
          have h2 := norm_nonneg (ζ j)
          rw [mul_pow]
          nlinarith [sq_nonneg s, mul_le_mul h1 h1 h2 zero_le_one]
      _ = s ^ 2 * n := by simp [mul_comm]
  have w823810 : ∀ t ∈ ball (0 : ℂ) 1, 0 ≤ -Real.log ‖t‖ := fun t ht => by
    have hlt : ‖t‖ < 1 := by simpa using ht
    have := Real.log_nonpos (norm_nonneg t) hlt.le
    linarith
  have w632629 : ∀ ζ ∈ ball (0 : v506607 n) 1, 0 ≤ J ζ := fun ζ hζ =>
    setIntegral_nonneg measurableSet_ball fun t ht =>
      mul_nonneg (mul_nonneg (by positivity) (w823810 t ht))
        (w052155 _ (hmem ζ hζ t (ball_subset_closedBall ht)) (s • ζ))
  have w029106 : ∀ ζ, 0 ≤ f ζ := fun ζ => by
    rw [w411111]
    by_cases h : ρ ζ = 0
    · simp [h]
    · exact mul_nonneg (hρ.2.1 ζ) (w632629 ζ (hsupp ζ h))
  have w847269 : Measurable (w665217 v) :=
    Finset.measurable_sum _ fun j _ => w044193 v (w984732 j)
  set c₀ : ℝ := 2 / Real.pi * (s ^ 2 * n) with hc₀
  have w654677 : 0 ≤ c₀ := by positivity
  set T : v506607 n → ENNReal := fun ζ => ∫⁻ t in ball (0 : ℂ) 1,
    ENNReal.ofReal (-Real.log ‖t‖) * ENNReal.ofReal (w665217 v (y + t • (s • ζ))) with hT
  have w918564 : ∀ ζ ∈ ball (0 : v506607 n) 1, ENNReal.ofReal (J ζ) ≤ ENNReal.ofReal c₀ * T ζ := by
    intro ζ hζ
    have hcont : ContinuousOn (fun t : ℂ => w292380 v (y + t • (s • ζ)) (s • ζ)) (closedBall 0 1) :=
      (w076078 isOpen_ball w573381 (s • ζ)).comp (by fun_prop) (fun t ht => hmem ζ hζ t ht)
    have hint' : IntegrableOn (fun t : ℂ => 2 / Real.pi * (-Real.log ‖t‖) * w292380 v (y + t • (s • ζ)) (s • ζ))
        (ball 0 1) := by
      have := (w411439.mul_continuousOn_of_subset hcont measurableSet_ball (isCompact_closedBall 0 1)
        ball_subset_closedBall).const_mul (2 / Real.pi)
      rw [IntegrableOn]
      simpa only [mul_assoc] using this
    rw [w513829, ofReal_integral_eq_lintegral_ofReal hint'
      ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun t ht =>
        mul_nonneg (mul_nonneg (by positivity) (w823810 t ht))
          (w052155 _ (hmem ζ hζ t (ball_subset_closedBall ht)) (s • ζ)))), hT,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_ball fun t ht => ?_
    have h1 := w592256 ζ hζ t ht
    have h2 : 0 ≤ 2 / Real.pi * (-Real.log ‖t‖) := mul_nonneg (by positivity) (w823810 t ht)
    calc ENNReal.ofReal (2 / Real.pi * (-Real.log ‖t‖) * w292380 v (y + t • (s • ζ)) (s • ζ))
        ≤ ENNReal.ofReal (c₀ * ((-Real.log ‖t‖) * w665217 v (y + t • (s • ζ)))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc _ ≤ 2 / Real.pi * (-Real.log ‖t‖) * (w665217 v (y + t • (s • ζ)) * (s ^ 2 * n)) :=
                mul_le_mul_of_nonneg_left h1 h2
            _ = _ := by rw [hc₀]; ring
      _ = _ := by rw [ENNReal.ofReal_mul w654677, ENNReal.ofReal_mul (w823810 t ht)]
  have hinner : ∀ t ∈ ball (0 : ℂ) 1, t ≠ 0 →
      ∫⁻ ζ, ENNReal.ofReal (ρ ζ) * ENNReal.ofReal (w665217 v (y + t • (s • ζ))) ≤
        ENNReal.ofReal (K * M * V₁) := by
    intro t ht w846707
    have w147913 : 0 < ‖t‖ := norm_pos_iff.2 w846707
    have hlt : ‖t‖ < 1 := by simpa using ht
    set a : ℝ := ‖t‖ * s with ha
    have ha0 : 0 < a := mul_pos w147913 hs
    have w994966 : a ≤ s := by rw [ha]; nlinarith
    set u : ℂ := t / ‖t‖ with hu
    have hu1 : ‖u‖ = 1 := by rw [hu, norm_div, Complex.norm_real, norm_norm, div_self w147913.ne']
    have w239453 : ∀ ζ : v506607 n, t • (s • ζ) = a • (u • ζ) := fun ζ => by
      ext j
      have htc : (‖t‖ : ℂ) ≠ 0 := by exact_mod_cast w147913.ne'
      simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul, hu, ha, Complex.ofReal_mul]
      field_simp
    simp_rw [w239453]
    have w836948 : ∫⁻ ζ, ENNReal.ofReal (ρ ζ) * ENNReal.ofReal (w665217 v (y + a • (u • ζ))) =
        ∫⁻ ζ, (fun ζ => ENNReal.ofReal (ρ ζ) * ENNReal.ofReal (w665217 v (y + a • ζ))) (u • ζ) :=
      lintegral_congr fun ζ => by simp only [hρ.2.2.2.2 u ζ hu1]
    rw [w836948]
    refine (w366145 hu1
      (fun ζ => ENNReal.ofReal (ρ ζ) * ENNReal.ofReal (w665217 v (y + a • ζ)))).trans_le ?_
    calc ∫⁻ ζ, ENNReal.ofReal (ρ ζ) * ENNReal.ofReal (w665217 v (y + a • ζ))
        ≤ ∫⁻ ζ, (ball (0 : v506607 n) 1).indicator
            (fun ζ => ENNReal.ofReal K * ENNReal.ofReal (w665217 v (y + a • ζ))) ζ := by
          refine lintegral_mono fun ζ => ?_
          by_cases h : ρ ζ = 0
          · simp [h]
          · rw [indicator_of_mem (hsupp ζ h)]
            gcongr
            exact hK ζ
      _ = ENNReal.ofReal K * ∫⁻ ζ in ball (0 : v506607 n) 1, ENNReal.ofReal (w665217 v (y + a • ζ)) := by
          rw [lintegral_indicator measurableSet_ball, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal K * (ENNReal.ofReal ((a ^ Module.finrank ℝ (v506607 n))⁻¹) *
            ∫⁻ x in ball y a, ENNReal.ofReal (w665217 v x)) := by
          rw [w151296 w847269.ennreal_ofReal y ha0]
      _ ≤ ENNReal.ofReal K * (ENNReal.ofReal ((a ^ Module.finrank ℝ (v506607 n))⁻¹) *
            (ENNReal.ofReal M * volume (ball y a))) := by
          gcongr
          exact w749115 a ⟨ha0, w994966⟩
      _ = ENNReal.ofReal (K * M * V₁) := by
          rw [Measure.addHaar_ball volume y ha0.le, ← w560572]
          have hpos : 0 < a ^ Module.finrank ℝ (v506607 n) := pow_pos ha0 _
          rw [← ENNReal.ofReal_mul hpos.le, ← ENNReal.ofReal_mul hM,
            ← ENNReal.ofReal_mul (inv_nonneg.2 hpos.le), ← ENNReal.ofReal_mul hK0]
          congr 1
          field_simp
  have hV0 : 0 ≤ V₁ := ENNReal.toReal_nonneg
  have w647923 : ENNReal.ofReal (w314126 ρ s v y - v y) ≤ ENNReal.ofReal (n * K * V₁ * s ^ 2 * M) := by
    rw [heq, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ w029106)]
    calc ∫⁻ ζ, ENNReal.ofReal (f ζ)
        ≤ ∫⁻ ζ, ENNReal.ofReal c₀ * (ENNReal.ofReal (ρ ζ) * T ζ) := by
          refine lintegral_mono fun ζ => ?_
          rw [w411111, ENNReal.ofReal_mul (hρ.2.1 ζ)]
          by_cases h : ρ ζ = 0
          · simp [h]
          · calc ENNReal.ofReal (ρ ζ) * ENNReal.ofReal (J ζ)
                ≤ ENNReal.ofReal (ρ ζ) * (ENNReal.ofReal c₀ * T ζ) := by
                  gcongr
                  exact w918564 ζ (hsupp ζ h)
              _ = _ := by ring
      _ = ENNReal.ofReal c₀ * ∫⁻ ζ, ∫⁻ t in ball (0 : ℂ) 1, ENNReal.ofReal (ρ ζ) *
            (ENNReal.ofReal (-Real.log ‖t‖) * ENNReal.ofReal (w665217 v (y + t • (s • ζ)))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          refine lintegral_congr fun ζ => ?_
          rw [hT, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal c₀ * ∫⁻ t in ball (0 : ℂ) 1, ∫⁻ ζ, ENNReal.ofReal (ρ ζ) *
            (ENNReal.ofReal (-Real.log ‖t‖) * ENNReal.ofReal (w665217 v (y + t • (s • ζ)))) := by
          congr 1
          refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
          refine (w770969.measurable.comp measurable_fst).ennreal_ofReal.mul ?_
          refine ((Real.measurable_log.comp (measurable_norm.comp measurable_snd)).neg.ennreal_ofReal).mul ?_
          exact (w847269.comp (by fun_prop : Continuous fun p : v506607 n × ℂ =>
            y + p.2 • (s • p.1)).measurable).ennreal_ofReal
      _ ≤ ENNReal.ofReal c₀ * ∫⁻ t in ball (0 : ℂ) 1,
            ENNReal.ofReal (-Real.log ‖t‖) * ENNReal.ofReal (K * M * V₁) := by
          refine mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_ball fun t ht => ?_) zero_le
          by_cases w846707 : t = 0
          · simp [w846707]
          · calc ∫⁻ ζ, ENNReal.ofReal (ρ ζ) *
                  (ENNReal.ofReal (-Real.log ‖t‖) * ENNReal.ofReal (w665217 v (y + t • (s • ζ))))
                = ENNReal.ofReal (-Real.log ‖t‖) *
                    ∫⁻ ζ, ENNReal.ofReal (ρ ζ) * ENNReal.ofReal (w665217 v (y + t • (s • ζ))) := by
                  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                  congr 1
                  ext ζ
                  ring
              _ ≤ _ := mul_le_mul_of_nonneg_left (hinner t ht w846707) zero_le
      _ = ENNReal.ofReal c₀ * (ENNReal.ofReal (Real.pi / 2) * ENNReal.ofReal (K * M * V₁)) := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← w463900,
            ← ofReal_integral_eq_lintegral_ofReal w411439
              ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ w823810))]
      _ = ENNReal.ofReal (n * K * V₁ * s ^ 2 * M) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul w654677]
          congr 1
          rw [hc₀]
          field_simp
  have hR : 0 ≤ n * K * V₁ * s ^ 2 * M :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hK0) hV0) (sq_nonneg s)) hM
  have := (ENNReal.ofReal_le_ofReal_iff hR).1 w647923
  linarith

end w439130.w772194.w855951
