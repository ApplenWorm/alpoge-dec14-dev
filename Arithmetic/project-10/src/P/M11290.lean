module
public import P.M46126
public import P.M45665
public import P.M19119
public import P.M04425

@[expose] public section

namespace w387988

open w351061 Real MeasureTheory UpperHalfPlane CongruenceSubgroup ModularGroup
open scoped MatrixGroups ModularForm ENNReal

private lemma w025273 (δ : SL(2, ℤ)) : Continuous fun τ : ℍ => δ • τ := by
  simp_rw [ModularGroup.sl_moeb]
  exact continuous_const_smul _

private lemma w566489 (δ : SL(2, ℤ)) :
    MeasurableSet ((fun τ : ℍ => δ • τ) '' fd) := by
  have : (fun τ : ℍ => δ • τ) '' fd = (fun τ : ℍ => δ⁻¹ • τ) ⁻¹' fd := by
    ext τ
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa [smul_smul] using hw
    · intro hτ
      exact ⟨δ⁻¹ • τ, hτ, by simp [smul_smul]⟩
  rw [this]
  exact (w025273 δ⁻¹).measurable isClosed_fd.measurableSet

private lemma w177830 (h Y : ℝ) : MeasurableSet (v815277 h Y) := by
  have w795422 : Measurable fun τ : ℍ => τ.re := UpperHalfPlane.continuous_re.measurable
  have w588651 : Measurable fun τ : ℍ => τ.im := UpperHalfPlane.continuous_im.measurable
  exact (measurableSet_le measurable_const w795422).inter
    ((measurableSet_lt w795422 measurable_const).inter (measurableSet_le measurable_const w588651))

private instance w547314 : Countable SL(2, ℤ) :=
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  Subtype.countable

private lemma w829408 (g : ℍ → ℂ) {s t : Set ℍ} (h : s ⊆ t) : w570503 g s ≤ w570503 g t :=
  lintegral_mono_set (Set.image_mono h)

private lemma w526301 (g : ℍ → ℂ) (A : ℤ → Set ℍ) :
    w570503 g (⋃ n, A n) ≤ ∑' n, w570503 g (A n) := by
  unfold w570503
  rw [Set.image_iUnion]
  exact lintegral_iUnion_le _ _

private lemma w895490 (γ : SL(2, ℤ)) (Y : ℝ) (n : ℤ) :
    (fun τ : ℍ => T ^ (-n) • τ) ''
        ((fun τ : ℍ => γ • τ) '' fd ∩ {τ | Y ≤ τ.im} ∩ {τ | ⌊τ.re⌋ = n}) ⊆
      (fun τ : ℍ => (T ^ (-n) * γ) • τ) '' fd ∩ v815277 1 Y := by
  rintro _ ⟨_, ⟨⟨⟨w, hw, rfl⟩, hY⟩, hn⟩, rfl⟩
  replace hY : Y ≤ (γ • w).im := hY
  replace hn : ⌊(γ • w).re⌋ = n := hn
  refine ⟨⟨w, hw, by simp [mul_smul]⟩, ?_, ?_, ?_⟩
  · rw [re_T_zpow_smul]
    have := Int.floor_le (γ • w).re
    rw [hn] at this
    push_cast
    linarith
  · rw [re_T_zpow_smul]
    have := Int.lt_floor_add_one (γ • w).re
    rw [hn] at this
    push_cast
    linarith
  · rw [im_T_zpow_smul]
    exact hY

theorem w640667 : w637685 := by
  intro w247499 g Y s hg hT hs
  set C : s × ℤ → Set ℍ := fun p =>
    (fun τ : ℍ => (T ^ (-p.2) * (p.1 : SL(2, ℤ))) • τ) '' fd ∩ v815277 1 Y with w517777
  have w220495 : ∀ γ : s, w570503 (g ∣[(2 : ℤ)] (γ : SL(2, ℤ)))
      (fd ∩ {τ | Y ≤ ((γ : SL(2, ℤ)) • τ).im}) ≤ ∑' n : ℤ, w570503 g (C (γ, n)) := by
    intro γ
    have hclosed : IsClosed (fd ∩ {τ : ℍ | Y ≤ ((γ : SL(2, ℤ)) • τ).im}) :=
      isClosed_fd.inter (isClosed_le continuous_const
        (UpperHalfPlane.continuous_im.comp (w025273 _)))
    rw [w247499 g γ _ (measurableEmbedding_coe.measurableSet_image.mpr hclosed.measurableSet)]
    have hcover : (fun τ : ℍ => (γ : SL(2, ℤ)) • τ) '' (fd ∩ {τ | Y ≤ ((γ : SL(2, ℤ)) • τ).im}) ⊆
        ⋃ n : ℤ, ((fun τ : ℍ => (γ : SL(2, ℤ)) • τ) '' fd ∩ {τ | Y ≤ τ.im} ∩
          {τ | ⌊τ.re⌋ = n}) := by
      rintro _ ⟨w, ⟨hw, hY⟩, rfl⟩
      exact Set.mem_iUnion.mpr ⟨⌊((γ : SL(2, ℤ)) • w).re⌋, ⟨⟨w, hw, rfl⟩, hY⟩, rfl⟩
    refine (w829408 g hcover).trans ((w526301 g _).trans (ENNReal.tsum_le_tsum ?_))
    intro n
    rw [← w311293 g hT (-n)]
    exact w829408 g (w895490 _ Y n)
  set ν : Measure ℍ := volume.comap UpperHalfPlane.coe
  have hf : AEMeasurable (fun τ : ℍ => ‖g τ‖ₑ ^ 2) ν :=
    (hg.measurable.enorm.pow_const 2).aemeasurable
  have w906346 : ∀ p, MeasurableSet (C p) := fun p =>
    (w566489 _).inter (w177830 1 Y)
  have hCS : ∀ p, C p ⊆ v815277 1 Y := fun p => Set.inter_subset_right
  have hae : ∀ᵐ τ ∂ν, {p | τ ∈ C p}.encard ≤ (2 : ℕ) := by
    have h0 := w890900
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with τ hτ
    refine (Set.encard_le_encard fun p hp => hp.1).trans ?_
    exact_mod_cast w715141 s hs τ hτ
  have w257393 := w528439 hf (w177830 1 Y) w906346 hCS 2 hae
  calc ∑' γ : s, w570503 (g ∣[(2 : ℤ)] (γ : SL(2, ℤ))) (fd ∩ {τ | Y ≤ ((γ : SL(2, ℤ)) • τ).im})
      ≤ ∑' γ : s, ∑' n : ℤ, w570503 g (C (γ, n)) := ENNReal.tsum_le_tsum w220495
    _ = ∑' p : s × ℤ, w570503 g (C p) := ENNReal.tsum_prod.symm
    _ ≤ 2 * w570503 g (v815277 1 Y) := by
      simp only [w110142]
      exact_mod_cast w257393

end w387988
