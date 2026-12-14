import P.M61363
import P.M03557
import P.M46124
import P.M91780


noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w439130.w772194

variable {n : ℕ}

open w430837 v898168 w173402

private theorem w454222 {Ω : Set (v506607 n)} (w976298 : IsOpen Ω) {y : v506607 n} {r : ℝ} (hr : 0 ≤ r)
    (hy : closedBall y r ⊆ Ω) : ∃ δ > 0, closedBall y (r + δ) ⊆ Ω := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall y r).exists_cthickening_subset_open w976298 hy
  exact ⟨δ, hδ, by rwa [cthickening_closedBall hδ.le hr, add_comm] at hsub⟩

private theorem w724583 {ρ : v506607 n → ℝ} (hρ : w163219 ρ) (w898539 : w225407)
    {Ω : Set (v506607 n)} (w976298 : IsOpen Ω) {u : v506607 n → ℂ} (hu : LocallyIntegrableOn u Ω)
    (w492371 : ∀ θ, w553128 Ω θ → ∀ j, ∫ y in Ω, u y * w117638 θ y (w984732 j) = 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {y : v506607 n} (hy : closedBall y (s + t) ⊆ Ω) :
    w592680 ρ s (Ω.indicator u) y =
      ∫ x, (∫ z, w928068 ρ t y z * w928068 ρ s z x) • Ω.indicator u x := by
  obtain ⟨δ, hδ, w616547⟩ := w454222 w976298 (by positivity) hy
  set w214037 : Set (v506607 n) := {z | ∃ ε > 0, closedBall z (s + ε) ⊆ Ω} with w751492
  have w711513 : IsOpen w214037 := by
    rw [Metric.isOpen_iff]
    rintro z ⟨ε, hε, hz⟩
    refine ⟨ε / 2, half_pos hε, fun w hw => ⟨ε / 2, half_pos hε, ?_⟩⟩
    refine (closedBall_subset_closedBall' ?_).trans hz
    rw [mem_ball] at hw
    linarith
  have hdiff : DifferentiableOn ℂ (w592680 ρ s (Ω.indicator u)) w214037 := by
    rintro z ⟨ε, hε, hz⟩
    exact (w052025 hρ w976298 hu w492371 hs
      ((closedBall_subset_closedBall (by linarith)).trans hz)).differentiableWithinAt
  have hball : closedBall y t ⊆ w214037 := by
    intro z hz
    refine ⟨δ, hδ, (closedBall_subset_closedBall' ?_).trans w616547⟩
    rw [mem_closedBall] at hz
    linarith
  have w495259 := w561968 w898539 hρ w711513 hdiff ht hball
  rw [← w777410 ht] at w495259
  rw [← w495259]
  have hsupp : Function.support (w928068 ρ t y) ⊆ closedBall y t := by
    intro x hx
    by_contra hx'
    rw [mem_closedBall, not_le] at hx'
    exact hx (w758947 hρ ht hx'.le)
  have w543639 : tsupport (w928068 ρ t y) ⊆ closedBall y t :=
    closure_minimal hsupp isClosed_closedBall
  refine w155196 hρ w976298 hu hs
    ((w401291 hρ t).comp (continuous_const.prodMk continuous_id))
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y t) hsupp) ?_
  refine (cthickening_subset_of_subset s w543639).trans ?_
  rw [cthickening_closedBall hs.le ht.le]
  simpa [add_comm] using hy

private theorem w140304 {ρ : v506607 n → ℝ} (hρ : w163219 ρ) (w898539 : w225407) {Ω : Set (v506607 n)}
    (w976298 : IsOpen Ω) {u : v506607 n → ℂ} (hu : LocallyIntegrableOn u Ω)
    (w492371 : ∀ θ, w553128 Ω θ → ∀ j, ∫ y in Ω, u y * w117638 θ y (w984732 j) = 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {y : v506607 n} (hy : closedBall y (s + t) ⊆ Ω) :
    w592680 ρ s (Ω.indicator u) y = w592680 ρ t (Ω.indicator u) y := by
  rw [w724583 hρ w898539 w976298 hu w492371 hs ht hy,
    w724583 hρ w898539 w976298 hu w492371 ht hs (by rwa [add_comm])]
  simp_rw [w789819 (ρ := ρ) s t]

private theorem w963493 {ρ : v506607 n → ℝ} (hρ : w163219 ρ) {ψ : v506607 n → ℝ} (hψ : Continuous ψ)
    {M : ℝ} (hM : ∀ x, ‖ψ x‖ ≤ M) (x : v506607 n) :
    Tendsto (fun s : ℝ => ∫ ζ, ρ ζ * ψ (x + s • ζ)) (𝓝[>] 0) (𝓝 (ψ x)) := by
  have w770969 : Continuous ρ := hρ.1.continuous
  have w550054 : Integrable ρ := Integrable.of_integral_ne_zero (by rw [hρ.2.2.2.1]; exact one_ne_zero)
  have hlim : Tendsto (fun s : ℝ => ∫ ζ, ρ ζ * ψ (x + s • ζ)) (𝓝 0) (𝓝 (∫ ζ, ρ ζ * ψ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ζ => ρ ζ * M) ?_ ?_ (w550054.mul_const M) ?_
    · exact Eventually.of_forall fun s => Continuous.aestronglyMeasurable (by fun_prop)
    · refine Eventually.of_forall fun s => Eventually.of_forall fun ζ => ?_
      rw [norm_mul, Real.norm_of_nonneg (hρ.2.1 ζ)]
      exact mul_le_mul_of_nonneg_left (hM _) (hρ.2.1 ζ)
    · refine Eventually.of_forall fun ζ => ?_
      have : Continuous fun s : ℝ => ρ ζ * ψ (x + s • ζ) :=
        continuous_const.mul (hψ.comp (continuous_const.add (continuous_id.smul continuous_const)))
      simpa using this.tendsto 0
  rw [integral_mul_const, hρ.2.2.2.1, one_mul] at hlim
  exact tendsto_nhdsWithin_of_tendsto_nhds hlim

private theorem w283294 {ρ : v506607 n → ℝ} (hρ : w163219 ρ) {Ω : Set (v506607 n)}
    (w976298 : IsOpen Ω) {u : v506607 n → ℂ} (hu : LocallyIntegrableOn u Ω) {ψ : v506607 n → ℝ} (hψ : Continuous ψ)
    (hψs : HasCompactSupport ψ) (w915863 : tsupport ψ ⊆ Ω) :
    Tendsto (fun s => ∫ z, ψ z • w592680 ρ s (Ω.indicator u) z) (𝓝[>] 0)
      (𝓝 (∫ x, ψ x • Ω.indicator u x)) := by
  obtain ⟨δ, hδ, w616547⟩ := hψs.isCompact.exists_cthickening_subset_open w976298 w915863
  obtain ⟨M, hM⟩ := hψ.bounded_above_of_compact_support hψs
  have w770969 : Continuous ρ := hρ.1.continuous
  have w550054 : Integrable ρ := Integrable.of_integral_ne_zero (by rw [hρ.2.2.2.1]; exact one_ne_zero)
  set C := cthickening δ (tsupport ψ) with hC
  have w190810 : IsCompact C := hψs.isCompact.cthickening
  set w799676 : ℝ → v506607 n → ℝ := fun s x => ∫ ζ, ρ ζ * ψ (x + s • ζ) with w456447
  have hconv : ∀ s, 0 < s → ∀ x, ∫ z, ψ z * w928068 ρ s z x = w799676 s x := by
    intro s hs x
    simp_rw [w992250 hρ s _ x, mul_comm (ψ _), ← smul_eq_mul]
    exact w777410 hs ψ x
  have hbound : ∀ s, 0 < s → s < δ → ∀ x, ‖w799676 s x‖ ≤ C.indicator (fun _ => M) x := by
    intro s hs hsδ x
    by_cases hx : x ∈ C
    · rw [indicator_of_mem hx]
      calc ‖w799676 s x‖ ≤ ∫ ζ, ‖ρ ζ * ψ (x + s • ζ)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ ζ, ρ ζ * M := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (w550054.mul_const M)
            (Eventually.of_forall fun ζ => ?_)
          simp only
          rw [norm_mul, Real.norm_of_nonneg (hρ.2.1 ζ)]
          exact mul_le_mul_of_nonneg_left (hM _) (hρ.2.1 ζ)
        _ = M := by rw [integral_mul_const, hρ.2.2.2.1, one_mul]
    · rw [indicator_of_notMem hx, norm_le_zero_iff]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun ζ => ?_)
      by_cases hζ : ρ ζ = 0
      · simp [hζ]
      have w543378 : ζ ∈ ball (0 : v506607 n) 1 := hρ.2.2.1 (subset_tsupport _ hζ)
      have hnot : x + s • ζ ∉ tsupport ψ := by
        intro hmem
        apply hx
        refine mem_cthickening_of_dist_le x (x + s • ζ) δ _ hmem ?_
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hs.le]
        rw [mem_ball_zero_iff] at w543378
        nlinarith [norm_nonneg ζ]
      simp [image_eq_zero_of_notMem_tsupport hnot]
  have w871345 : ∀ s, Continuous (w799676 s) := by
    intro s
    refine continuous_of_dominated (bound := fun ζ => ρ ζ * M) (fun x => ?_) (fun x => ?_)
      (w550054.mul_const M) (Eventually.of_forall fun ζ => ?_)
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · refine Eventually.of_forall fun ζ => ?_
      rw [norm_mul, Real.norm_of_nonneg (hρ.2.1 ζ)]
      exact mul_le_mul_of_nonneg_left (hM _) (hρ.2.1 ζ)
    · exact continuous_const.mul (hψ.comp (continuous_id.add continuous_const))
  have w682161 : IntegrableOn (Ω.indicator u) C :=
    (hu.integrableOn_compact_subset w616547 w190810).indicator w976298.measurableSet
  have hlim : Tendsto (fun s => ∫ x, w799676 s x • Ω.indicator u x) (𝓝[>] 0)
      (𝓝 (∫ x, ψ x • Ω.indicator u x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (C.indicator fun x => M * ‖Ω.indicator u x‖) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun s => ((w871345 s).aestronglyMeasurable).smul
        ((aestronglyMeasurable_indicator_iff w976298.measurableSet).2 hu.aestronglyMeasurable)
    · filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
      refine Eventually.of_forall fun x => ?_
      rw [norm_smul]
      have := hbound s hs.1 hs.2 x
      by_cases hx : x ∈ C
      · rw [indicator_of_mem hx] at this ⊢
        exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
      · rw [indicator_of_notMem hx] at this ⊢
        have h0 : ‖w799676 s x‖ = 0 := le_antisymm this (norm_nonneg _)
        simp [h0]
    · exact (integrable_indicator_iff w190810.measurableSet).2 (w682161.norm.const_mul M)
    · exact Eventually.of_forall fun x =>
        (w963493 hρ hψ hM x).smul_const (Ω.indicator u x)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
  rw [w155196 hρ w976298 hu hs.1 hψ hψs
    ((cthickening_mono hs.2.le _).trans w616547)]
  simp_rw [hconv s hs.1]

theorem w480510 : w673065 := by
  intro _ w898539 n Ω u w976298 hu w492371
  obtain ⟨ρ, hρ⟩ := (w898539 n).1
  set T := fun s => w592680 ρ s (Ω.indicator u) with hT
  have hr : ∀ y, ∃ r : ℝ, y ∈ Ω → 0 < r ∧ closedBall y r ⊆ Ω := by
    intro y
    by_cases hy : y ∈ Ω
    · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 w976298 y hy
      exact ⟨ε / 2, fun _ => ⟨half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hb⟩⟩
    · exact ⟨1, fun h => absurd h hy⟩
  choose r hr using hr
  set h : v506607 n → ℂ := fun y => T (r y / 2) y with hh
  have key : ∀ y ∈ Ω, ∀ s, 0 < s → closedBall y (2 * s) ⊆ Ω → h y = T s y := by
    intro y hy s hs hsub
    obtain ⟨hr0, w877478⟩ := hr y hy
    have hm : 0 < min (r y / 2) s := lt_min (half_pos hr0) hs
    have e1 : T (r y / 2) y = T (min (r y / 2) s) y :=
      w140304 hρ w898539 w976298 hu w492371 (half_pos hr0) hm
        ((closedBall_subset_closedBall (by linarith [min_le_left (r y / 2) s])).trans w877478)
    have e2 : T s y = T (min (r y / 2) s) y :=
      w140304 hρ w898539 w976298 hu w492371 hs hm
        ((closedBall_subset_closedBall (by linarith [min_le_right (r y / 2) s])).trans hsub)
    simp only [hh]
    rw [e1, e2]
  have hdiff : DifferentiableOn ℂ h Ω := by
    intro w253539 hy0
    obtain ⟨hr0, w877478⟩ := hr w253539 hy0
    have w000881 : T (r w253539 / 4) =ᶠ[𝓝 w253539] h := by
      filter_upwards [ball_mem_nhds w253539 (by positivity : 0 < r w253539 / 4)] with y hy
      have hsub : closedBall y (2 * (r w253539 / 4)) ⊆ Ω := by
        refine (closedBall_subset_closedBall' ?_).trans w877478
        rw [mem_ball] at hy
        linarith
      exact (key y (w877478 (ball_subset_closedBall (ball_subset_ball (by linarith) hy)))
        _ (by positivity) hsub).symm
    exact ((w052025 hρ w976298 hu w492371 (by positivity)
      ((closedBall_subset_closedBall (by linarith)).trans w877478)).congr_of_eventuallyEq w000881.symm).differentiableWithinAt
  refine ⟨h, hdiff, ?_⟩
  have hloc : LocallyIntegrableOn (fun x => u x - h x) Ω :=
    hu.sub (hdiff.continuousOn.locallyIntegrableOn w976298.measurableSet)
  have hz := w976298.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
  · rw [EventuallyEq, ae_restrict_iff' w976298.measurableSet]
    filter_upwards [hz] with x hx w535796
    exact sub_eq_zero.1 (hx w535796)
  intro ψ hψ hψs w915863
  obtain ⟨δ, hδ, w616547⟩ := hψs.isCompact.exists_cthickening_subset_open w976298 w915863
  have hK : IsCompact (tsupport ψ) := hψs
  have w421116 : Integrable fun x => ψ x • u x := by
    have := (hu.integrableOn_compact_subset w915863 hK).continuousOn_smul hψ.continuous.continuousOn hK
    refine (integrableOn_iff_integrable_of_support_subset ?_).1 this
    intro x hx
    exact subset_tsupport _ (left_ne_zero_of_smul hx)
  have w555506 : Integrable fun x => ψ x • h x := by
    have := (hdiff.continuousOn.mono w915863).integrableOn_compact (μ := volume) hK
    have := this.continuousOn_smul hψ.continuous.continuousOn hK
    refine (integrableOn_iff_integrable_of_support_subset ?_).1 this
    intro x hx
    exact subset_tsupport _ (left_ne_zero_of_smul hx)
  have w442967 : (fun x => ψ x • Ω.indicator u x) = fun x => ψ x • u x := by
    ext x
    by_cases hx : ψ x = 0
    · simp [hx]
    · rw [indicator_of_mem (w915863 (subset_tsupport _ hx))]
  have hconst : Tendsto (fun s => ∫ z, ψ z • T s z) (𝓝[>] 0) (𝓝 (∫ z, ψ z • h z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with s hs
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ tsupport ψ
    · simp only
      rw [key z (w915863 hz) s hs.1 ((closedBall_subset_cthickening hz _).trans
        ((cthickening_mono (by linarith [hs.2]) _).trans w616547))]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hlim := w283294 hρ w976298 hu hψ.continuous hψs w915863
  rw [w442967] at hlim
  have heq := tendsto_nhds_unique hlim hconst
  simp only [smul_sub]
  rw [integral_sub w421116 w555506, heq, sub_self]

end w439130.w772194
