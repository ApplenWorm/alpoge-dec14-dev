import P.M73269

noncomputable section

namespace w439130.w705092.w113691

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open w439130.w705092.Field w439130.w705092.w541206

namespace w271827

lemma w997832 {U : Set ℂ} {Φ : ℂ → ℂ} (hU : IsOpen U) (hΦ : DifferentiableOn ℂ Φ U)
    {z : ℂ} (hz : z ∈ U) (hd : deriv Φ z ≠ 0) :
    ∃ W : Set ℂ, IsOpen W ∧ z ∈ W ∧ W ⊆ U ∧ Set.InjOn Φ W := by
  have hs := (hΦ.analyticAt (hU.mem_nhds hz)).hasStrictDerivAt
  have he := hs.hasStrictFDerivAt_equiv hd
  refine ⟨(he.toOpenPartialHomeomorph Φ).source ∩ U,
    (he.toOpenPartialHomeomorph Φ).open_source.inter hU,
    ⟨he.mem_toOpenPartialHomeomorph_source, hz⟩, Set.inter_subset_right, ?_⟩
  have hi := (he.toOpenPartialHomeomorph Φ).injOn
  rw [he.toOpenPartialHomeomorph_coe] at hi
  exact hi.mono Set.inter_subset_left

lemma v738330 {U : Set ℂ} {Φ : ℂ → ℂ} (hU : IsOpen U) (hΦ : DifferentiableOn ℂ Φ U) :
    ∃ W : ℕ → Set ℂ, (∀ n, IsOpen (W n)) ∧ (∀ n, W n ⊆ U) ∧ (∀ n, Set.InjOn Φ (W n)) ∧
      ∀ z ∈ U, deriv Φ z ≠ 0 → ∃ n, z ∈ W n := by
  classical
  let V : Set ℂ := {z | z ∈ U ∧ deriv Φ z ≠ 0}
  let B : ℂ → Set ℂ := fun z =>
    if h : z ∈ V then Classical.choose (w997832 hU hΦ h.1 h.2) else ∅
  have hB : ∀ z, IsOpen (B z) ∧ B z ⊆ U ∧ Set.InjOn Φ (B z) := by
    intro z
    by_cases h : z ∈ V
    · have := Classical.choose_spec (w997832 hU hΦ h.1 h.2)
      simp only [B, h, ↓reduceDIte]
      exact ⟨this.1, this.2.2.1, this.2.2.2⟩
    · simp only [B, h, ↓reduceDIte]
      exact ⟨isOpen_empty, Set.empty_subset _, Set.injOn_empty _⟩
  have w236528 : ∀ z ∈ V, z ∈ B z := by
    intro z h
    simp only [B, h, ↓reduceDIte]
    exact (Classical.choose_spec (w997832 hU hΦ h.1 h.2)).2.1
  obtain ⟨T, w433252, w236722, hTU⟩ :=
    TopologicalSpace.isOpen_biUnion_countable V B (fun z _ => (hB z).1)
  obtain ⟨f, hf⟩ := (w236722.insert 0).exists_eq_range (Set.insert_nonempty 0 T)
  refine ⟨fun n => B (f n), fun n => (hB _).1, fun n => (hB _).2.1, fun n => (hB _).2.2, ?_⟩
  intro z hz hd
  have hzV : z ∈ ⋃ i ∈ V, B i := Set.mem_biUnion (show z ∈ V from ⟨hz, hd⟩) (w236528 z ⟨hz, hd⟩)
  rw [← hTU] at hzV
  obtain ⟨i, w941877, hzi⟩ := Set.mem_iUnion₂.1 hzV
  have : i ∈ Set.range f := hf ▸ Set.mem_insert_of_mem 0 w941877
  obtain ⟨n, rfl⟩ := this
  exact ⟨n, hzi⟩

lemma v232785 (w : ℂ) :
    ENNReal.ofReal |((ContinuousLinearMap.toSpanSingleton ℂ w).restrictScalars ℝ).det| =
      ‖w‖ₑ ^ 2 := by
  have h1 : ((ContinuousLinearMap.toSpanSingleton ℂ w).restrictScalars ℝ).det =
      Algebra.norm ℝ (ContinuousLinearMap.toSpanSingleton ℂ w).det :=
    LinearMap.det_restrictScalars
  rw [h1, ContinuousLinearMap.det_toSpanSingleton, Algebra.norm_complex_apply,
    Complex.normSq_eq_norm_sq, abs_of_nonneg (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm]

end w271827

theorem w434359 : w271827 := by
  intro U Φ h hU hΦ hh
  classical
  obtain ⟨W, w909655, hWU, w996341, hcov⟩ := w271827.v738330 hU hΦ
  set A : ℕ → Set ℂ := disjointed W with w948971
  have w106705 : ∀ n, MeasurableSet (A n) :=
    MeasurableSet.disjointed (fun n => (w909655 n).measurableSet)
  have hAU : ∀ n, A n ⊆ U := fun n => (disjointed_subset W n).trans (hWU n)
  have w376120 : ∀ n, Set.InjOn Φ (A n) := fun n => (w996341 n).mono (disjointed_subset W n)
  have w427365 : ∀ z ∈ U, deriv Φ z ≠ 0 → ∃ n, z ∈ A n := by
    intro z hz hd
    obtain ⟨n, hn⟩ := hcov z hz hd
    have hz' : z ∈ ⋃ n, W n := Set.mem_iUnion.2 ⟨n, hn⟩
    rw [← iUnion_disjointed] at hz'
    exact Set.mem_iUnion.1 hz'
  let f' : ℂ → ℂ →L[ℝ] ℂ := fun z =>
    (ContinuousLinearMap.toSpanSingleton ℂ (deriv Φ z)).restrictScalars ℝ
  have w197245 : ∀ n, ∀ x ∈ A n, HasFDerivWithinAt Φ (f' x) (A n) x := by
    intro n x hx
    have hx' : DifferentiableAt ℂ Φ x := hΦ.differentiableAt (hU.mem_nhds (hAU n hx))
    exact (hx'.hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have w246726 : ∀ n, MeasurableEmbedding ((A n).domRestrict Φ) := fun n =>
    measurableEmbedding_of_fderivWithin (w106705 n) (w197245 n) (w376120 n)
  let g : ℕ → ℂ → ℝ≥0∞ := fun n => Function.extend ((A n).domRestrict Φ) (fun x => h x) 0
  have hgm : ∀ n, Measurable (g n) := fun n =>
    (w246726 n).measurable_extend (hh.comp measurable_subtype_coe) measurable_const
  have w988825 : ∀ n, ∀ x ∈ A n, g n (Φ x) = h x := fun n x hx =>
    (w246726 n).injective.extend_apply (fun x : A n => h x) 0 ⟨x, hx⟩
  have hsupp : ∀ n, Function.support (g n) ⊆ Φ '' A n := by
    intro n T hT
    by_contra hT'
    apply hT
    simp only [g]
    rw [Function.extend_apply']
    · rfl
    · rintro ⟨x, rfl⟩
      exact hT' ⟨x, x.2, rfl⟩
  have w167635 : ∀ T, ∑' z : {z ∈ U | Φ z = T ∧ deriv Φ z ≠ 0}, h z ≤ ∑' n, g n T := by
    intro T
    let idx : {z ∈ U | Φ z = T ∧ deriv Φ z ≠ 0} → ℕ := fun z =>
      Nat.find (w427365 z z.2.1 z.2.2.2)
    have hidx : ∀ z, (z : ℂ) ∈ A (idx z) := fun z => Nat.find_spec (w427365 z z.2.1 z.2.2.2)
    have hinj : Function.Injective idx := by
      intro z w hzw
      apply Subtype.ext
      have hw := hidx w
      rw [← hzw] at hw
      exact w376120 (idx z) (hidx z) hw (z.2.2.1.trans w.2.2.1.symm)
    calc ∑' z : {z ∈ U | Φ z = T ∧ deriv Φ z ≠ 0}, h z
        = ∑' z : {z ∈ U | Φ z = T ∧ deriv Φ z ≠ 0}, g (idx z) T := by
          refine tsum_congr fun z => ?_
          rw [← w988825 _ _ (hidx z), z.2.2.1]
      _ ≤ ∑' n, g n T := ENNReal.tsum_comp_le_tsum_of_injective hinj (fun n => g n T)
  calc ∫⁻ T, ∑' z : {z ∈ U | Φ z = T ∧ deriv Φ z ≠ 0}, h z
      ≤ ∫⁻ T, ∑' n, g n T := lintegral_mono w167635
    _ = ∑' n, ∫⁻ T, g n T := lintegral_tsum fun n => (hgm n).aemeasurable
    _ = ∑' n, ∫⁻ z in A n, h z * ‖deriv Φ z‖ₑ ^ 2 := by
        refine tsum_congr fun n => ?_
        rw [← setLIntegral_eq_of_support_subset (hsupp n),
          lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (w106705 n) (w197245 n) (w376120 n)]
        refine setLIntegral_congr_fun (w106705 n) fun x hx => ?_
        simp only [f']
        rw [w988825 n x hx, w271827.v232785, mul_comm]
    _ = ∫⁻ z in ⋃ n, A n, h z * ‖deriv Φ z‖ₑ ^ 2 :=
        (lintegral_iUnion w106705 (disjoint_disjointed W) _).symm
    _ ≤ ∫⁻ z in U, h z * ‖deriv Φ z‖ₑ ^ 2 := lintegral_mono_set (Set.iUnion_subset hAU)

end w439130.w705092.w113691
