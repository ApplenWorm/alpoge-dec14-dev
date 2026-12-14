import P.M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w439130.w772194

variable {n : ℕ}

private lemma w163219.v425929 {ρ : v506607 n → ℝ} (hρ : w163219 ρ) : Integrable ρ :=
  hρ.1.continuous.integrable_of_hasCompactSupport
    ((isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport ρ)
      (hρ.2.2.1.trans ball_subset_closedBall))

private lemma w163219.v642424 {ρ : v506607 n → ℝ} (hρ : w163219 ρ) : HasCompactSupport ρ :=
  (isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport ρ)
    (hρ.2.2.1.trans ball_subset_closedBall)

private lemma w163219.v649053 {ρ : v506607 n → ℝ} (hρ : w163219 ρ) {ζ : v506607 n} (hζ : ρ ζ ≠ 0) :
    ‖ζ‖ < 1 :=
  mem_ball_zero_iff.1 (hρ.2.2.1 (subset_tsupport ρ hζ))

private lemma w069511 : ContDiff ℝ ∞ (w142498 : v506607 n → ℝ) := by
  unfold w142498
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private lemma w667326 (n : ℕ) : ∃ ρ : v506607 n → ℝ, w163219 ρ := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  set g : v506607 n → ℝ := fun ζ => φ (w142498 ζ) with w697879
  have hg : ContDiff ℝ ∞ g := φ.contDiff.comp w069511
  have hg0 : ∀ ζ, 0 ≤ g ζ := fun ζ => φ.nonneg
  have hsupp : tsupport g ⊆ ball 0 1 := by
    have h1 : Function.support g ⊆ {ζ | w142498 ζ ≤ 1 / 4} := by
      intro ζ hζ
      have : w142498 ζ ∈ Function.support φ := hζ
      rw [φ.support_eq, Real.ball_eq_Ioo] at this
      have h2 : w142498 ζ < 0 + (1 / 4 : ℝ) := this.2
      show w142498 ζ ≤ 1 / 4
      linarith
    refine (closure_minimal h1 (isClosed_le w069511.continuous continuous_const)).trans ?_
    intro ζ hζ
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 fun i => ?_)
      (by norm_num)
    have hi : ‖ζ i‖ ^ 2 ≤ w142498 ζ :=
      Finset.single_le_sum (f := fun j => ‖ζ j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have : w142498 ζ ≤ 1 / 4 := hζ
    nlinarith [norm_nonneg (ζ i)]
  have w783857 : HasCompactSupport g := (isCompact_closedBall 0 1).of_isClosed_subset
    (isClosed_tsupport g) (hsupp.trans ball_subset_closedBall)
  have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport w783857
  have hpos : 0 < ∫ ζ, g ζ := by
    rw [integral_pos_iff_support_of_nonneg hg0 hgi]
    have hopen : IsOpen (Function.support g) := by
      have : Function.support g = w142498 ⁻¹' Function.support φ := rfl
      rw [this, φ.support_eq]
      exact isOpen_ball.preimage w069511.continuous
    refine hopen.measure_pos _ ⟨0, ?_⟩
    show φ (w142498 0) ≠ 0
    rw [φ.one_of_mem_closedBall (by simpa [w142498] using φ.rIn_pos.le)]
    exact one_ne_zero
  refine ⟨fun ζ => (∫ ξ, g ξ)⁻¹ * g ζ, contDiff_const.mul hg,
    fun ζ => mul_nonneg (inv_nonneg.2 hpos.le) (hg0 ζ), tsupport_mul_subset_right.trans hsupp, ?_, ?_⟩
  · rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']
  · intro c ζ hc
    have : w142498 (c • ζ) = w142498 ζ := by simp [w142498, hc]
    simp only [w697879, this]

private lemma w388808 {Ω : Set (v506607 n)} {w : v506607 n → ℝ} (w976298 : IsOpen Ω)
    (hw : UpperSemicontinuousOn w Ω) : Measurable (Ω.indicator w) := by
  refine measurable_of_restrict_of_restrict_compl w976298.measurableSet ?_ ?_
  · have : Ω.domRestrict (Ω.indicator w) = Ω.domRestrict w := by
      ext x; exact Set.indicator_of_mem x.2 w
    rw [this]
    exact (upperSemicontinuousOn_iff_restrict.2 hw).measurable
  · have : Ωᶜ.domRestrict (Ω.indicator w) = fun _ => 0 := by
      ext x; exact Set.indicator_of_notMem x.2 w
    rw [this]
    exact measurable_const

private lemma w668776.v983619 {Ω K : Set (v506607 n)} {w : v506607 n → ℝ} (w976298 : IsOpen Ω)
    (hw : w668776 Ω w) (hK : IsCompact K) (w099806 : K ⊆ Ω) : ∃ M, ∀ x ∈ K, |w x| ≤ M := by
  refine hK.induction_on (p := fun t => ∃ M, ∀ x ∈ t, |w x| ≤ M) ⟨0, by simp⟩
    (fun _ _ hst ⟨M, hM⟩ => ⟨M, fun x hx => hM x (hst hx)⟩)
    (fun _ _ ⟨M, hM⟩ ⟨N, hN⟩ => ⟨max M N, fun x hx => hx.elim
      (fun h => (hM x h).trans (le_max_left _ _)) (fun h => (hN x h).trans (le_max_right _ _))⟩) ?_
  intro x hx
  obtain ⟨b, hb⟩ := hw.2 x (w099806 hx)
  have hu : ∀ᶠ z in 𝓝 x, w z < w x + 1 := by
    have := hw.1 x (w099806 hx) (w x + 1) (by linarith)
    rwa [w976298.nhdsWithin_eq (w099806 hx)] at this
  refine ⟨{z | b ≤ w z ∧ w z < w x + 1}, mem_nhdsWithin_of_mem_nhds (hb.and hu),
    max |b| |w x + 1|, fun z hz => ?_⟩
  rw [abs_le]
  constructor
  · linarith [neg_abs_le b, le_max_left |b| |w x + 1|, hz.1]
  · linarith [le_abs_self (w x + 1), le_max_right |b| |w x + 1|, hz.2]

private lemma w668776.w876481 {Ω K : Set (v506607 n)} {w : v506607 n → ℝ} (w976298 : IsOpen Ω)
    (hw : w668776 Ω w) (hK : IsCompact K) (w099806 : K ⊆ Ω) :
    ∃ G : v506607 n → ℝ, Measurable G ∧ Integrable G ∧ (∃ M, ∀ z, |G z| ≤ M) ∧ EqOn G w K := by
  obtain ⟨M, hM⟩ := hw.v983619 w976298 hK w099806
  have w723505 : Measurable (K.indicator (Ω.indicator w)) :=
    (w388808 w976298 hw.1).indicator hK.measurableSet
  have hbound : ∀ z, |K.indicator (Ω.indicator w) z| ≤ max M 0 := by
    intro z
    by_cases hz : z ∈ K
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (w099806 hz)]
      exact (hM z hz).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hz, abs_zero]
      exact le_max_right _ _
  refine ⟨K.indicator (Ω.indicator w), w723505, ?_, ⟨max M 0, hbound⟩, fun z hz => ?_⟩
  · rw [integrable_indicator_iff hK.measurableSet]
    exact Measure.integrableOn_of_bounded hK.measure_lt_top.ne
      (w388808 w976298 hw.1).aestronglyMeasurable (M := M)
      (ae_restrict_of_forall_mem hK.measurableSet fun z hz => by
        rw [Real.norm_eq_abs, Set.indicator_of_mem (w099806 hz)]
        exact hM z hz)
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (w099806 hz)]

private lemma w985486 {ρ G : v506607 n → ℝ} {M : ℝ} (hρ : w163219 ρ)
    (hG : Measurable G) (hM : ∀ z, |G z| ≤ M) {p : ℂ → v506607 n → v506607 n}
    (hp : Continuous (Function.uncurry p)) :
    Integrable (fun ζ => ρ ζ * Real.circleAverage (fun c => G (p c ζ)) 0 1) ∧
      Real.circleAverage (fun c => ∫ ζ, ρ ζ * G (p c ζ)) 0 1 =
        ∫ ζ, ρ ζ * Real.circleAverage (fun c => G (p c ζ)) 0 1 := by
  set μ : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  set F : ℝ → v506607 n → ℝ := fun θ ζ => ρ ζ * G (p (circleMap 0 1 θ) ζ) with w408452
  have hmeas : Measurable (Function.uncurry F) := by
    have h1 : Continuous fun q : ℝ × v506607 n => p (circleMap 0 1 q.1) q.2 :=
      hp.comp (((continuous_circleMap 0 1).comp continuous_fst).prodMk continuous_snd)
    exact (hρ.1.continuous.measurable.comp measurable_snd).mul (hG.comp h1.measurable)
  have hF : Integrable (Function.uncurry F) (μ.prod volume) := by
    refine Integrable.mono' ((integrable_const M).mul_prod hρ.v425929)
      hmeas.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    simp only [Function.uncurry, w408452, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ.2.1 q.2)]
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM _) (hρ.2.1 _)
  have w645889 : ∀ f : ℂ → ℝ,
      Real.circleAverage f 0 1 = (2 * Real.pi)⁻¹ * ∫ θ, f (circleMap 0 1 θ) ∂μ := by
    intro f
    rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le, smul_eq_mul]
  have hinner : ∀ ζ, ρ ζ * Real.circleAverage (fun c => G (p c ζ)) 0 1 =
      (2 * Real.pi)⁻¹ * ∫ θ, F θ ζ ∂μ := by
    intro ζ
    simp only [w408452]
    rw [w645889, integral_const_mul]
    ring
  refine ⟨?_, ?_⟩
  · simp_rw [hinner]
    exact hF.integral_prod_right.const_mul _
  · rw [w645889]
    simp_rw [hinner]
    rw [integral_const_mul, integral_integral_swap hF]

private lemma w354954 {ρ : v506607 n → ℝ} (hρ : w163219 ρ) (f : v506607 n → ℝ)
    {c : ℂ} (hc : ‖c‖ = 1) : ∫ ζ, ρ ζ * f (c • ζ) = ∫ ζ, ρ ζ * f ζ := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have w836948 : MeasurePreserving (fun z : ℂ => c * z) := by
    let u : Circle := ⟨c, mem_sphere_zero_iff_norm.2 hc⟩
    convert (rotation u).measurePreserving using 1
    exact funext fun z => by rw [rotation_apply]
  have hT : MeasurePreserving (fun ζ : v506607 n => c • ζ) := volume_preserving_pi fun _ => w836948
  have hE : MeasurableEmbedding (fun ζ : v506607 n => c • ζ) :=
    (Homeomorph.smulOfNeZero c hc0).measurableEmbedding
  calc ∫ ζ, ρ ζ * f (c • ζ) = ∫ ζ, (fun ξ => ρ ξ * f ξ) (c • ζ) := by
        congr 1
        ext ζ
        simp only [hρ.2.2.2.2 c ζ hc]
    _ = ∫ ζ, ρ ζ * f ζ := hT.integral_comp hE (fun ξ => ρ ξ * f ξ)

private lemma w835923 {ρ G : v506607 n → ℝ} (hρ : w163219 ρ) (hG : Integrable G)
    {s : ℝ} (hs : 0 < s) : ContDiff ℝ ∞ (fun x => ∫ ζ, ρ ζ * G (x + s • ζ)) := by
  set φ : v506607 n → ℝ := fun t => ρ ((-s⁻¹) • t) with w700043
  have hφ : ContDiff ℝ ∞ φ := hρ.1.comp (contDiff_const_smul _)
  have hφc : HasCompactSupport φ := hρ.v642424.comp_smul (by simp [hs.ne'])
  have key : (fun x => ∫ ζ, ρ ζ * G (x + s • ζ)) = fun x =>
      |((-s) ^ Module.finrank ℝ (v506607 n))⁻¹| • convolution φ G (ContinuousLinearMap.lsmul ℝ ℝ) volume x := by
    ext x
    have h := Measure.integral_comp_smul (volume : Measure (v506607 n)) (fun t => φ t * G (x - t)) (-s)
    rw [convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [smul_eq_mul] at h
    rw [← h]
    congr 1
    ext ζ
    have h1 : (-s⁻¹) • ((-s) • ζ) = ζ := by
      rw [smul_smul, neg_mul_neg, inv_mul_cancel₀ hs.ne', one_smul]
    have h2 : x - (-s) • ζ = x + s • ζ := by rw [neg_smul, sub_neg_eq_add]
    rw [w700043]
    dsimp only
    rw [h1, h2]
  rw [key]
  exact (hφc.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hφ hG.locallyIntegrable).const_smul _

private lemma w492575 {ρ G w : v506607 n → ℝ} (hρ : w163219 ρ) {s : ℝ} (hs : 0 < s)
    {x : v506607 n} (h : ∀ z ∈ ball x s, G z = w z) :
    w314126 ρ s w x = ∫ ζ, ρ ζ * G (x + s • ζ) := by
  unfold w314126
  congr 1
  ext ζ
  by_cases hζ : ρ ζ = 0
  · simp [hζ]
  · rw [h]
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
    exact mul_lt_of_lt_one_right hs (hρ.v649053 hζ)

private lemma w900208 {ρ G : v506607 n → ℝ} {M : ℝ} (hρ : w163219 ρ) (hG : Measurable G)
    (hM : ∀ z, |G z| ≤ M) {q : v506607 n → v506607 n} (hq : Continuous q) :
    Integrable (fun ζ => ρ ζ * G (q ζ)) := by
  refine Integrable.mono' (hρ.v425929.mul_const M)
    (hρ.1.continuous.measurable.mul (hG.comp hq.measurable)).aestronglyMeasurable
    (Eventually.of_forall fun ζ => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ.2.1 ζ)]
  exact mul_le_mul_of_nonneg_left (hM _) (hρ.2.1 _)

private lemma w310372 {f g : v506607 n → ℝ} {y : v506607 n} (h : f =ᶠ[𝓝 y] g) (v : v506607 n) :
    w292380 f y v = w292380 g y v := by
  have h' : fderiv ℝ f =ᶠ[𝓝 y] fderiv ℝ g := h.eventuallyEq_nhds.mono fun z hz => hz.fderiv_eq
  have : fderiv ℝ (fderiv ℝ f) y = fderiv ℝ (fderiv ℝ g) y := h'.fderiv_eq
  simp only [w292380, this]

private lemma w979893 {Ω : Set (v506607 n)} {w ρ : v506607 n → ℝ} (w976298 : IsOpen Ω)
    (hw : w735272 Ω w) (hρ : w163219 ρ) {s : ℝ} (hs : 0 < s) {y : v506607 n}
    (hy : closedBall y s ⊆ Ω) : w y ≤ w314126 ρ s w y := by
  obtain ⟨G, w723505, -, ⟨M, hM⟩, w089497⟩ := hw.1.w876481 w976298 (isCompact_closedBall y s) hy
  rw [w492575 hρ hs fun z hz => w089497 (ball_subset_closedBall hz)]
  obtain ⟨hint, heq⟩ := w985486 (p := fun c ζ => y + c • (s • ζ)) hρ w723505 hM
    (by rw [Function.uncurry_def]; fun_prop)
  have w836948 : Real.circleAverage (fun c => ∫ ζ, ρ ζ * G (y + c • (s • ζ))) 0 1 =
      ∫ ζ, ρ ζ * G (y + s • ζ) := by
    refine Real.circleAverage_const_on_circle fun c hc => ?_
    rw [abs_one, mem_sphere_zero_iff_norm] at hc
    rw [show (fun ζ => ρ ζ * G (y + c • (s • ζ))) = fun ζ => ρ ζ * G (y + s • (c • ζ)) from
      funext fun ζ => by rw [smul_comm]]
    exact w354954 hρ (fun ζ => G (y + s • ζ)) hc
  rw [← w836948, heq]
  have w740289 : ∀ ζ, ρ ζ ≠ 0 → ∀ c : ℂ, ‖c‖ ≤ 1 → y + c • (s • ζ) ∈ closedBall y s :=
    fun ζ hζ c hc => by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, norm_smul,
        Real.norm_of_nonneg hs.le]
      have h1 := (hρ.v649053 hζ).le
      calc ‖c‖ * (s * ‖ζ‖) ≤ 1 * (s * 1) := by gcongr
        _ = s := by ring
  calc w y = ∫ ζ, ρ ζ * w y := by rw [integral_mul_const, hρ.2.2.2.1, one_mul]
    _ ≤ _ := integral_mono (hρ.v425929.mul_const _) hint fun ζ => ?_
  by_cases hζ : ρ ζ = 0
  · simp [hζ]
  refine mul_le_mul_of_nonneg_left ?_ (hρ.2.1 ζ)
  rw [Real.circleAverage_congr_sphere (f₂ := fun c => w (y + c • (s • ζ))) fun c hc => by
    rw [abs_one, mem_sphere_zero_iff_norm] at hc
    exact w089497 (w740289 ζ hζ c hc.le)]
  exact hw.2 y (s • ζ) fun c hc => hy (w740289 ζ hζ c (mem_closedBall_zero_iff.1 hc))

theorem w296798 : w307212 := by
  intro w351863 n
  refine ⟨w667326 n, fun Ω w ρ w976298 hw hρ => ⟨fun y hy => ?_, fun s hs y hy => ?_⟩⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 w976298 y hy
    have hK : closedBall y (ε / 2) ⊆ Ω := (closedBall_subset_ball (by linarith)).trans hball
    obtain ⟨G, w723505, -, ⟨M, hM⟩, w089497⟩ := hw.1.w876481 w976298 (isCompact_closedBall y _) hK
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hε)] with s hs
      exact ha.trans_le
        (w979893 w976298 hw hρ hs.1 ((closedBall_subset_closedBall hs.2.le).trans hK))
    · have hu : ∀ᶠ z in 𝓝 y, w z < (w y + a) / 2 := by
        have := hw.1.1 y hy ((w y + a) / 2) (by linarith)
        rwa [w976298.nhdsWithin_eq hy] at this
      obtain ⟨η, hη, w052094⟩ := Metric.eventually_nhds_iff_ball.1 hu
      filter_upwards [Ioo_mem_nhdsGT (lt_min hη (half_pos hε))] with s hs
      have hs0 : 0 < s := hs.1
      have hsub : ∀ z ∈ ball y s, z ∈ closedBall y (ε / 2) ∧ z ∈ ball y η := fun z hz =>
        ⟨ball_subset_closedBall (ball_subset_ball (hs.2.le.trans (min_le_right _ _)) hz),
          ball_subset_ball (hs.2.le.trans (min_le_left _ _)) hz⟩
      rw [w492575 hρ hs0 fun z hz => w089497 (hsub z hz).1]
      calc ∫ ζ, ρ ζ * G (y + s • ζ) ≤ ∫ ζ, ρ ζ * ((w y + a) / 2) :=
            integral_mono (w900208 hρ w723505 hM (by fun_prop))
              (hρ.v425929.mul_const _) fun ζ => ?_
        _ = (w y + a) / 2 := by rw [integral_mul_const, hρ.2.2.2.1, one_mul]
        _ < a := by linarith
      by_cases hζ : ρ ζ = 0
      · simp [hζ]
      refine mul_le_mul_of_nonneg_left ?_ (hρ.2.1 ζ)
      have hmem : y + s • ζ ∈ ball y s := by
        rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0.le]
        exact mul_lt_of_lt_one_right hs0 (hρ.v649053 hζ)
      rw [w089497 (hsub _ hmem).1]
      exact (w052094 _ (hsub _ hmem).2).le
  · obtain ⟨δ, hδ, w616547⟩ := (isCompact_closedBall y s).exists_cthickening_subset_open w976298 hy
    rw [cthickening_closedBall hδ.le hs.le y] at w616547
    obtain ⟨G, w723505, w498175, ⟨M, hM⟩, w089497⟩ :=
      hw.1.w876481 w976298 (isCompact_closedBall y _) w616547
    set u : v506607 n → ℝ := fun x => ∫ ζ, ρ ζ * G (x + s • ζ) with w428303
    have hu : ContDiff ℝ ∞ u := w835923 hρ w498175 hs
    have w752278 : ∀ x ∈ ball y δ, w314126 ρ s w x = u x := fun x hx =>
      w492575 hρ hs fun z hz => w089497 (by
        rw [mem_closedBall]
        rw [mem_ball] at hx hz
        linarith [dist_triangle z x y])
    have w000881 : w314126 ρ s w =ᶠ[𝓝 y] u := Filter.eventually_of_mem (ball_mem_nhds y hδ) w752278
    refine ⟨hu.contDiffAt.congr_of_eventuallyEq w000881, w979893 w976298 hw hρ hs hy, fun v => ?_⟩
    rw [w310372 w000881]
    have w905566 : w735272 (ball y (δ / 2)) u := by
      refine ⟨⟨hu.continuous.upperSemicontinuous.upperSemicontinuousOn _, fun x _ =>
        ⟨u x - 1, ((hu.continuous.tendsto x).eventually (Ioi_mem_nhds (by linarith))).mono
          fun z hz => le_of_lt hz⟩⟩, ?_⟩
      intro x v w573381
      obtain ⟨hint, heq⟩ := w985486 (p := fun c ζ => x + c • v + s • ζ) hρ w723505
        hM (by rw [Function.uncurry_def]; fun_prop)
      simp only [w428303]
      rw [heq]
      refine integral_mono (w900208 hρ w723505 hM (by fun_prop)) hint fun ζ => ?_
      by_cases hζ : ρ ζ = 0
      · simp [hζ]
      refine mul_le_mul_of_nonneg_left ?_ (hρ.2.1 ζ)
      have hmem : ∀ c ∈ closedBall (0 : ℂ) 1, x + c • v + s • ζ ∈ closedBall y (δ + s) :=
        fun c hc => by
          have h1 := w573381 c hc
          rw [mem_ball] at h1
          rw [mem_closedBall]
          have h2 : ‖s • ζ‖ < s := by
            rw [norm_smul, Real.norm_of_nonneg hs.le]
            exact mul_lt_of_lt_one_right hs (hρ.v649053 hζ)
          calc dist (x + c • v + s • ζ) y ≤ dist (x + c • v) y + ‖s • ζ‖ := by
                rw [dist_eq_norm, dist_eq_norm, add_sub_right_comm]
                exact norm_add_le _ _
            _ ≤ δ + s := by linarith
      have h0 := hmem 0 (by simp)
      simp only [zero_smul, add_zero] at h0
      rw [w089497 h0, Real.circleAverage_congr_sphere (f₂ := fun c => w (x + s • ζ + c • v))
        fun c hc => by
          rw [abs_one] at hc
          simp only
          rw [add_right_comm x (s • ζ)]
          exact w089497 (hmem c (sphere_subset_closedBall hc))]
      exact hw.2 (x + s • ζ) v fun c hc => w616547 (by rw [add_right_comm]; exact hmem c hc)
    have w935917 := (w351863 n (ball y (δ / 2)) u isOpen_ball w905566.1).2 w905566
    exact w935917 y (mem_ball_self (half_pos hδ)) u hu (by rw [sub_self]; exact isLocalMax_const) v

end w439130.w772194
