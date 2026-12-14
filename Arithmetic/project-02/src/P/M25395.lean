import P.M10377

noncomputable section

namespace w439130.w705092.v651840

open w772194 (w566298 w316825 w095509 w823998)

namespace w995425

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
open w772194 (v506607)

variable {Y : Type} [MeasurableSpace Y] {n : ℕ} [TopologicalSpace Y]

theorem w958538 (C : w310941 Y n) (hG : C.w767388) (hg : C.w265654) {O : Set (v506607 n)}
    {σ : v506607 n → Y} (hs : C.w166675 O σ) : MeasurableEmbedding (O.domRestrict σ) := by
  have := hG.borel
  have hc : Continuous (O.domRestrict σ) := continuousOn_iff_continuous_domRestrict.1 hs.2.2.1
  have hind : IsInducing (O.domRestrict σ) := by
    refine IsInducing.of_comp hc hG.cont ?_
    have : C.p ∘ O.domRestrict σ = Subtype.val := by
      funext ξ; exact hs.2.2.2 ξ ξ.2
    rw [this]; exact IsInducing.subtypeVal
  have hinj : Function.Injective (O.domRestrict σ) := by
    intro a b hab
    apply Subtype.ext
    have := congrArg C.p hab
    simpa [hs.2.2.2 a a.2, hs.2.2.2 b b.2] using this
  have hrange : IsOpen (range (O.domRestrict σ)) := by
    rw [range_domRestrict]; exact (hg.w793227 O σ hs).1
  exact (IsOpenEmbedding.mk ⟨hind, hinj⟩ hrange).measurableEmbedding

theorem w758013 (C : w310941 Y n) {O : Set (v506607 n)} {σ : v506607 n → Y} (hs : C.w166675 O σ)
    (A : Set Y) (ξ : v506607 n) :
    ∑' x : C.p ⁻¹' {ξ}, (A ∩ σ '' O).indicator (1 : Y → ℝ≥0∞) x =
      {η | η ∈ O ∧ σ η ∈ A}.indicator 1 ξ := by
  classical
  by_cases h : ξ ∈ O ∧ σ ξ ∈ A
  · rw [indicator_of_mem (show ξ ∈ {η | η ∈ O ∧ σ η ∈ A} from h)]
    have hp : σ ξ ∈ C.p ⁻¹' {ξ} := by simp [hs.2.2.2 ξ h.1]
    rw [tsum_eq_single (⟨σ ξ, hp⟩ : C.p ⁻¹' {ξ})]
    · exact indicator_of_mem (show σ ξ ∈ A ∩ σ '' O from ⟨h.2, mem_image_of_mem σ h.1⟩) _
    · rintro ⟨x, hx⟩ w713276
      apply indicator_of_notMem
      rintro ⟨-, η, hη, rfl⟩
      apply w713276
      have : η = ξ := by
        have := hs.2.2.2 η hη
        simp only [mem_preimage, mem_singleton_iff] at hx
        rw [← this, hx]
      subst this; rfl
  · rw [indicator_of_notMem (show ξ ∉ {η | η ∈ O ∧ σ η ∈ A} from h)]
    apply ENNReal.tsum_eq_zero.2
    rintro ⟨x, hx⟩
    apply indicator_of_notMem
    rintro ⟨hxA, η, hη, rfl⟩
    apply h
    have h1 : η = ξ := by
      have h2 : C.p (σ η) = ξ := hx
      rwa [hs.2.2.2 η hη] at h2
    subst h1
    exact ⟨hη, hxA⟩

theorem w223351 (C : w310941 Y n) (hG : C.w767388) (hg : C.w265654) {O : Set (v506607 n)}
    {σ : v506607 n → Y} (hs : C.w166675 O σ) :
    C.μ.restrict (σ '' O) = Measure.map (O.domRestrict σ) (Measure.comap Subtype.val volume) := by
  have := hG.borel
  have he := w958538 C hG hg hs
  have hO : MeasurableSet O := hs.1.measurableSet
  have w107972 : MeasurableEmbedding (Subtype.val : O → v506607 n) := MeasurableEmbedding.subtype_coe hO
  have w102701 : MeasurableSet (σ '' O) := (hg.w793227 O σ hs).1.measurableSet
  ext A hA
  rw [Measure.restrict_apply hA, he.map_apply, w107972.comap_apply]
  have hS : Subtype.val '' (O.domRestrict σ ⁻¹' A) = {η | η ∈ O ∧ σ η ∈ A} := by
    ext η; constructor
    · rintro ⟨ξ, hξ, rfl⟩; exact ⟨ξ.2, hξ⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨η, h1⟩, h2, rfl⟩
  have w898539 : MeasurableSet {η | η ∈ O ∧ σ η ∈ A} := by
    rw [← hS]; exact w107972.measurableSet_image.2 (he.measurable hA)
  rw [hS, ← lintegral_indicator_one (hA.inter w102701), hG.mass _ (measurable_one.indicator
    (hA.inter w102701))]
  simp_rw [w758013 C hs A]
  rw [lintegral_indicator_one w898539, Measure.restrict_apply w898539]
  congr 1
  exact inter_eq_left.2 (fun η hη => hs.2.1 hη.1)

theorem w605475 (C : w310941 Y n) (hG : C.w767388) (hg : C.w265654) : ∀ O σ, C.w166675 O σ →
    (∀ P : Y → Prop, (∀ᵐ x ∂C.μ.restrict (σ '' O), P x) ↔ ∀ᵐ ξ ∂volume.restrict O, P (σ ξ)) ∧
      ∀ g : Y → ℝ≥0∞, ∫⁻ x in σ '' O, g x ∂C.μ = ∫⁻ ξ in O, g (σ ξ) := by
  intro O σ hs
  have hO : MeasurableSet O := hs.1.measurableSet
  refine ⟨fun P => ?_, fun g => ?_⟩
  · rw [w223351 C hG hg hs, (w958538 C hG hg hs).ae_map_iff, ae_restrict_iff_subtype hO]
    rfl
  · rw [w223351 C hG hg hs, (w958538 C hG hg hs).lintegral_map, ← lintegral_subtype_comap hO]
    rfl

theorem w224399 (C : w310941 Y n) (hG : C.w767388) (hg : C.w265654) : C.w370008 := by
  have := hG.borel
  have := hG.second
  have := hG.t2
  have hdom : MeasurableSet C.v202846 := (hG.isOpen.preimage hG.cont).measurableSet
  have w527694 : Measurable C.p := hG.cont.measurable
  have hae : ∀ᵐ x ∂C.μ, x ∈ C.v202846 := by
    rw [ae_iff]
    have hm : MeasurableSet {x | ¬ x ∈ C.v202846} := hdom.compl
    rw [← lintegral_indicator_one hm, hG.mass _ (measurable_one.indicator hm),
      setLIntegral_congr_fun hG.isOpen.measurableSet (g := fun _ => 0) ?_, lintegral_zero]
    intro ξ hξ
    apply ENNReal.tsum_eq_zero.2
    rintro ⟨x, hx⟩
    apply indicator_of_notMem
    simp only [mem_setOf_eq, not_not]
    show C.p x ∈ C.base
    rw [show C.p x = ξ from hx]; exact hξ
  have hsplit : ∀ O d (σ : Fin d → v506607 n → Y), IsOpen O → C.v149832 O σ →
      C.μ.restrict (C.p ⁻¹' O) = ∑ i, C.μ.restrict (σ i '' O) := by
    intro O d σ hO w217862
    have hU : C.p ⁻¹' O = ⋃ i, σ i '' O := by
      ext x; constructor
      · intro hx
        obtain ⟨i, -, hi⟩ := (w217862.2 (C.p x) hx).2.2 (show x ∈ C.p ⁻¹' {C.p x} from rfl)
        exact mem_iUnion.2 ⟨i, C.p x, hx, hi⟩
      · intro hx
        obtain ⟨i, η, hη, rfl⟩ := mem_iUnion.1 hx
        show C.p (σ i η) ∈ O
        rw [(w217862.1 i).2.2.2 η hη]; exact hη
    rw [hU, Measure.restrict_iUnion, Measure.sum_fintype]
    · intro i j hij
      show Disjoint (σ i '' O) (σ j '' O)
      refine disjoint_left.2 ?_
      rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
      have hab : b = a := by
        have h2 := congrArg C.p hba
        rwa [(w217862.1 j).2.2.2 b hb, (w217862.1 i).2.2.2 a ha] at h2
      subst hab
      exact hij ((w217862.2 _ ha).2.1 (mem_univ i) (mem_univ j) hba.symm)
    · intro i; exact (hg.w793227 O (σ i) (w217862.1 i)).1.measurableSet
  have hfin : ∀ K, IsCompact K → K ⊆ C.base → C.μ (C.p ⁻¹' K) < ⊤ := by
    intro K hK w594884
    rw [← Measure.map_apply w527694 hK.isClosed.measurableSet]
    refine hK.measure_lt_top_of_nhdsWithin fun ξ hξ => ?_
    obtain ⟨r, hr, w877478⟩ := Metric.isOpen_iff.1 hG.isOpen ξ (w594884 hξ)
    refine ⟨ball ξ r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds ξ hr), ?_⟩
    rw [Measure.map_apply w527694 measurableSet_ball]
    obtain ⟨d, σ, w217862⟩ := hG.split (ball ξ r) isOpen_ball (convex_ball ξ r) w877478
    rw [← Measure.restrict_apply_univ, hsplit _ d σ isOpen_ball w217862, Measure.coe_finset_sum,
      Finset.sum_apply]
    refine ENNReal.sum_lt_top.2 fun i _ => ?_
    have h1 := (w605475 C hG hg _ _ (w217862.1 i)).2 (fun _ => 1)
    simp only [setLIntegral_one] at h1
    rw [Measure.restrict_apply_univ, h1]
    exact measure_ball_lt_top
  have w423081 : ∀ g : Y → ℝ≥0∞, ContinuousOn g C.v202846 →
      ∫⁻ x, g x ∂C.μ = ∫⁻ ξ in C.base, ∑' x : C.p ⁻¹' {ξ}, g x := by
    intro g w783857
    classical
    have hm : Measurable (C.v202846.indicator g) := by
      rw [← piecewise_eq_indicator]
      exact w783857.measurable_piecewise continuousOn_const hdom
    rw [lintegral_congr_ae (hae.mono fun x hx => (indicator_of_mem hx g).symm), hG.mass _ hm]
    refine setLIntegral_congr_fun hG.isOpen.measurableSet fun ξ hξ => ?_
    refine tsum_congr fun x => indicator_of_mem ?_ g
    show C.p x ∈ C.base
    rw [show C.p x = ξ from x.2]; exact hξ
  refine ⟨hae, hfin, w423081, hsplit, w605475 C hG hg, ?_, ?_⟩
  · intro E _ _ O σ g hs
    have hO : MeasurableSet O := hs.1.measurableSet
    have he := w958538 C hG hg hs
    refine ⟨?_, fun q => ?_⟩
    · rw [w223351 C hG hg hs, he.integral_map, ← integral_subtype_comap hO]; rfl
    · rw [w223351 C hG hg hs, he.memLp_map_measure_iff, ← map_comap_subtype_coe hO,
        (MeasurableEmbedding.subtype_coe hO).memLp_map_measure_iff]; rfl
  · intro E _ g w783857
    have w387345 : AEStronglyMeasurable g C.μ := by
      have h1 := w783857.aestronglyMeasurable (μ := C.μ) hdom
      rwa [Measure.restrict_eq_self_of_ae_mem hae] at h1
    have w700477 : ∀ K, IsCompact K → K ⊆ C.base → ∃ M, ∀ x ∈ C.p ⁻¹' K, ‖g x‖ ≤ M := by
      intro K hK w594884
      exact (hg.proper K hK w594884).exists_bound_of_continuousOn (w783857.mono (preimage_mono w594884))
    refine ⟨w387345, fun K q hK => ?_, fun W hW w673740 w703229 => ?_⟩
    · obtain ⟨hKc, w594884, h0⟩ := hK
      have hs : MeasurableSet (C.p ⁻¹' K) := w527694 hKc.isClosed.measurableSet
      obtain ⟨M, hM⟩ := w700477 K hKc w594884
      have : IsFiniteMeasure (C.μ.restrict (C.p ⁻¹' K)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hfin K hKc w594884⟩
      have hr : MemLp g q (C.μ.restrict (C.p ⁻¹' K)) :=
        MemLp.of_bound w387345.restrict M (ae_restrict_of_forall_mem hs hM)
      have heq : g =ᵐ[C.μ] (C.p ⁻¹' K).indicator g := by
        refine hae.mono fun x hx => ?_
        by_cases hxK : x ∈ C.p ⁻¹' K
        · rw [indicator_of_mem hxK]
        · rw [indicator_of_notMem hxK, h0 x hx hxK]
      exact (memLp_congr_ae heq).2 ((memLp_indicator_iff_restrict hs).2 hr)
    · obtain ⟨M, hM⟩ := w700477 (closure W) w673740 w703229
      have hsub : C.p ⁻¹' W ⊆ C.p ⁻¹' closure W := preimage_mono subset_closure
      have hs : MeasurableSet (C.p ⁻¹' W) := (hW.preimage hG.cont).measurableSet
      refine ⟨⟨M, fun x hx => hM x (hsub hx)⟩, fun q => ?_⟩
      have : IsFiniteMeasure (C.μ.restrict (C.p ⁻¹' W)) :=
        ⟨by rw [Measure.restrict_apply_univ]
            exact (measure_mono hsub).trans_lt (hfin _ w673740 w703229)⟩
      show MemLp g q (C.μ.restrict (C.p ⁻¹' W))
      exact MemLp.of_bound w387345.restrict M
        (ae_restrict_of_forall_mem hs fun x hx => hM x (hsub hx))

end w995425

theorem w995425 : w766227 := by
  intro w932139 n Y _ _ C hG
  exact w995425.w224399 C hG (w932139 n Y C hG)

end w439130.w705092.v651840
