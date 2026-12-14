import P.M66415
import P.M31508

noncomputable section

open MeasureTheory Set Filter Topology

namespace w439130.w705092.Core.w528820
open w772194 (v506607 w142498)

variable {Y : Type} [TopologicalSpace Y] {N : ℕ}

private def w680797 (Ω₀ : Set Y) (e : Y → Y) : (Y → ℂ) →ₗ[ℂ] (Y → ℂ) where
  toFun f := Ω₀.indicator (f ∘ e)
  map_add' f g := by
    ext y
    by_cases hy : y ∈ Ω₀ <;> simp [hy]
  map_smul' c f := by
    ext y
    by_cases hy : y ∈ Ω₀ <;> simp [hy]

omit [TopologicalSpace Y] in
private lemma w034240 (Ω₀ : Set Y) (e : Y → Y) (f : Y → ℂ) (y : Y) :
    w680797 Ω₀ e f y = Ω₀.indicator (f ∘ e) y := rfl

private lemma w360974 (V : w166840 Y N) {e : Y → Y} (hc : Continuous e)
    (hp : ∀ y, V.p (e y) = V.p y) (w976298 : ∀ y ∈ V.Ω, e y ∈ V.Ω) {O : Set (v506607 N)} {σ : v506607 N → Y}
    (h : V.w166675 O σ) : V.w166675 O (e ∘ σ) :=
  ⟨h.1, hc.comp_continuousOn h.2.1, fun ξ hξ => ⟨w976298 _ (h.2.2 ξ hξ).1, by
    simp only [Function.comp_apply, hp, (h.2.2 ξ hξ).2]⟩⟩

omit [TopologicalSpace Y] in
private lemma w530414 {s : Set Y} {A : Set (Y → ℂ)} (hA : ∀ f ∈ A, ∀ y ∉ s, f y = 0) :
    ∀ f ∈ Submodule.span ℂ A, ∀ y ∉ s, f y = 0 := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hA x hx
  | zero => intro y _; rfl
  | add x y _ _ hx hy => intro z hz; simp [hx z hz, hy z hz]
  | smul a x _ hx => intro z hz; simp [hx z hz]

section
variable (V : w166840 Y N) (Ω₀ : Set Y)

private lemma w814755 {e : Y → Y} (hc : Continuous e) (hp : ∀ y, V.p (e y) = V.p y)
    (w976298 : ∀ y ∈ Ω₀, e y ∈ V.Ω) {f : Y → ℂ} (hf : V.w750543 f) :
    (w166840.mk Ω₀ V.p V.Δ).w750543 (w680797 Ω₀ e f) := by
  intro O σ hσ
  have hs : V.w166675 O (e ∘ σ) := ⟨hσ.1, hc.comp_continuousOn hσ.2.1, fun ξ hξ =>
    ⟨w976298 _ (hσ.2.2 ξ hξ).1, by simp only [Function.comp_apply, hp]; exact (hσ.2.2 ξ hξ).2⟩⟩
  refine (hf O (e ∘ σ) hs).congr fun ξ hξ => ?_
  simp only [Function.comp_apply, w034240]
  rw [indicator_of_mem (hσ.2.2 ξ hξ).1]
  rfl

private lemma w247278 (w005232 : IsClopen ((↑) ⁻¹' Ω₀ : Set V.Ω)) {g : Y → ℂ}
    (hg : (w166840.mk Ω₀ V.p V.Δ).w750543 g) (hz : ∀ y ∉ Ω₀, g y = 0) : V.w750543 g := by
  obtain ⟨W, hW, w179694⟩ := isOpen_induced_iff.mp w005232.isOpen
  obtain ⟨W', hW', w691610⟩ := isOpen_induced_iff.mp w005232.isClosed.isOpen_compl
  have w487940 : ∀ y ∈ V.Ω, y ∈ W → y ∈ Ω₀ := fun y hy w072924 => by
    have : (⟨y, hy⟩ : V.Ω) ∈ (Subtype.val ⁻¹' W : Set V.Ω) := w072924
    rw [w179694] at this
    exact this
  have w000604 : ∀ y ∈ V.Ω, y ∈ W' → y ∉ Ω₀ := fun y hy w072924 => by
    have : (⟨y, hy⟩ : V.Ω) ∈ (Subtype.val ⁻¹' W' : Set V.Ω) := w072924
    rw [w691610] at this
    exact this
  have w990987 : ∀ y ∈ V.Ω, y ∈ Ω₀ → y ∈ W := fun y hy hy0 => by
    have : (⟨y, hy⟩ : V.Ω) ∈ (Subtype.val ⁻¹' Ω₀ : Set V.Ω) := hy0
    rw [← w179694] at this
    exact this
  have w360598 : ∀ y ∈ V.Ω, y ∉ Ω₀ → y ∈ W' := fun y hy hy0 => by
    have : (⟨y, hy⟩ : V.Ω) ∈ (Subtype.val ⁻¹' Ω₀ : Set V.Ω)ᶜ := hy0
    rw [← w691610] at this
    exact this
  intro O σ hσ ξ hξ
  obtain ⟨hO, w617200, w751958⟩ := hσ
  by_cases h0 : σ ξ ∈ Ω₀
  · have w465270 : IsOpen (O ∩ σ ⁻¹' W) := w617200.isOpen_inter_preimage hO hW
    have w665027 : ξ ∈ O ∩ σ ⁻¹' W := ⟨hξ, w990987 _ (w751958 ξ hξ).1 h0⟩
    have hs : (w166840.mk Ω₀ V.p V.Δ).w166675 (O ∩ σ ⁻¹' W) σ :=
      ⟨w465270, w617200.mono inter_subset_left, fun ζ hζ =>
        ⟨w487940 _ (w751958 ζ hζ.1).1 hζ.2, (w751958 ζ hζ.1).2⟩⟩
    exact ((hg _ σ hs ξ w665027).differentiableAt (w465270.mem_nhds w665027)).differentiableWithinAt
  · have w502098 : IsOpen (O ∩ σ ⁻¹' W') := w617200.isOpen_inter_preimage hO hW'
    have w865909 : ξ ∈ O ∩ σ ⁻¹' W' := ⟨hξ, w360598 _ (w751958 ξ hξ).1 h0⟩
    have w000881 : (g ∘ σ) =ᶠ[𝓝 ξ] fun _ => (0 : ℂ) :=
      Filter.mem_of_superset (w502098.mem_nhds w865909) fun ζ hζ =>
        hz _ (w000604 _ (w751958 ζ hζ.1).1 hζ.2)
    exact ((differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq w000881).differentiableWithinAt

end

theorem w872012 (V : w166840 Y N) (Ω₀ : Set Y) {K : Type}
    [Fintype K] (E : K → Y ≃ₜ Y) (hp : ∀ k y, V.p (E k y) = V.p y) (w976298 : ∀ k y, E k y ∈ V.Ω ↔ y ∈ V.Ω)
    (h0 : Ω₀ ⊆ V.Ω) (w005232 : IsClopen ((↑) ⁻¹' Ω₀ : Set V.Ω))
    (hdisj : ∀ k k' y y', y ∈ Ω₀ → y' ∈ Ω₀ → E k y = E k' y' → k = k')
    (hcov : ∀ y ∈ V.Ω, ∃ k, ∃ y₀ ∈ Ω₀, E k y₀ = y) (φ : Y → ℝ) (hφ : ∀ k y, φ (E k y) = φ y) :
    dim (V.v832321 φ) = Fintype.card K * dim ((w166840.mk Ω₀ V.p V.Δ).v832321 φ) ∧
      dim (V.v179057 φ) = Fintype.card K * dim ((w166840.mk Ω₀ V.p V.Δ).v179057 φ) := by
  set V₀ : w166840 Y N := w166840.mk Ω₀ V.p V.Δ with w846249
  have hps : ∀ k y, V.p ((E k).symm y) = V.p y := fun k y => by
    simpa using (hp k ((E k).symm y)).symm
  have w711513 : ∀ k y, (E k).symm y ∈ V.Ω ↔ y ∈ V.Ω := fun k y => by
    simpa using (w976298 k ((E k).symm y)).symm
  have w398641 : ∀ k y, φ ((E k).symm y) = φ y := fun k y => by
    simpa using (hφ k ((E k).symm y)).symm
  let T : K → (Y → ℂ) →ₗ[ℂ] (Y → ℂ) := fun k => w680797 Ω₀ (E k)
  let X' : K → (Y → ℂ) →ₗ[ℂ] (Y → ℂ) := fun k => LinearMap.funLeft ℂ ℂ (E k).symm
  have w931580 : ∀ k g y, X' k g y = g ((E k).symm y) := fun _ _ _ => rfl
  have w099499 : ∀ k f, V.w750543 f → V₀.w750543 (T k f) := fun k f hf =>
    w814755 V Ω₀ (E k).continuous (hp k) (fun y hy => (w976298 k y).2 (h0 hy)) hf
  have w503291 : ∀ k g, V₀.w750543 g → (∀ y ∉ Ω₀, g y = 0) → V.w750543 (X' k g) := fun k g hg hz O σ hσ =>
    w247278 V Ω₀ w005232 hg hz O ((E k).symm ∘ σ)
      (w360974 V (E k).symm.continuous (hps k) (fun y hy => (w711513 k y).2 hy) hσ)
  have w521011 : ∀ k f y, y ∉ Ω₀ → T k f y = 0 := fun k f y hy => indicator_of_notMem hy _
  have zeroX : ∀ k g, (∀ y ∉ Ω₀, g y = 0) → ∀ y ∉ V.Ω, X' k g y = 0 := fun k g hz y hy =>
    hz _ fun h => hy ((w711513 k y).1 (h0 h))
  have w002448 : ∀ k f y, y ∈ Ω₀ → T k f y = f (E k y) := fun k f y hy => indicator_of_mem hy _
  have w805613 : ∀ A : Set (Y → ℂ), (∀ f ∈ A, ∀ y ∉ V.Ω, f y = 0) →
      ∀ f ∈ Submodule.span ℂ A, (∀ k, T k f = 0) → f = 0 := fun A hA f hf hT => by
    funext y
    by_cases hy : y ∈ V.Ω
    · obtain ⟨k, y₀, hy₀, rfl⟩ := hcov y hy
      have := congrFun (hT k) y₀
      rwa [w002448 k f y₀ hy₀] at this
    · exact w530414 hA f hf y hy
  have w909317 : ∀ A : Set (Y → ℂ), (∀ f ∈ A, ∀ y ∉ Ω₀, f y = 0) →
      ∀ g : K → Y → ℂ, (∀ k, g k ∈ Submodule.span ℂ A) → ∑ k, X' k (g k) = 0 → ∀ k, g k = 0 := by
    intro A hA g hg hsum k
    funext y
    by_cases hy : y ∈ Ω₀
    · have := congrFun hsum (E k y)
      rw [Finset.sum_apply, Finset.sum_eq_single k] at this
      · simpa [w931580] using this
      · intro k' _ hk'
        rw [w931580]
        refine w530414 hA (g k') (hg k') _ fun hm => hk' ?_
        exact hdisj k' k _ y hm hy (by simp)
      · intro h; exact absurd (Finset.mem_univ k) h
    · exact w530414 hA (g k) (hg k) y hy
  refine ⟨w100895.w500785 _ _ T X' ?_ ?_ (w805613 _ fun f hf => hf.2.1) (w909317 _ fun f hf => hf.2.1),
    w100895.w500785 _ _ T X' ?_ ?_ (w805613 _ fun f hf => hf.2.1) (w909317 _ fun f hf => hf.2.1)⟩
  ·
    rintro k f ⟨hf, -, C, hC⟩
    refine ⟨w099499 k f hf, w521011 k f, C, fun y hy => ?_⟩
    have hy' : y ∈ Ω₀ := hy
    rw [w002448 k f y hy', ← hφ k y]
    exact hC _ ((w976298 k y).2 (h0 hy'))
  ·
    rintro k g ⟨hg, hz, C, hC⟩
    refine ⟨w503291 k g hg hz, zeroX k g hz, max C 0, fun y hy => ?_⟩
    rw [w931580]
    by_cases hs : (E k).symm y ∈ Ω₀
    · calc ‖g ((E k).symm y)‖ ^ 2 ≤ C * Real.exp (φ ((E k).symm y)) := hC _ hs
        _ ≤ max C 0 * Real.exp (φ y) := by
          rw [w398641]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · rw [hz _ hs]; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      exact mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  ·
    rintro k f ⟨hf, -, hm⟩
    refine ⟨w099499 k f hf, w521011 k f, lt_of_le_of_lt ?_ hm⟩
    refine lintegral_mono fun ξ => ?_
    beta_reduce
    rw [tsum_subtype (V₀.v288850 ξ) (fun x => ‖T k f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))),
      tsum_subtype (V.v288850 ξ) (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)))]
    conv_rhs => rw [← (E k).toEquiv.tsum_eq]
    refine ENNReal.tsum_le_tsum fun y => ?_
    by_cases hy : y ∈ V₀.v288850 ξ
    · have hy0 : y ∈ Ω₀ := hy.1
      have hE : (E k).toEquiv y ∈ V.v288850 ξ :=
        ⟨(w976298 k y).2 (h0 hy0), by simpa [hp] using hy.2⟩
      rw [indicator_of_mem hy, indicator_of_mem hE, w002448 k f y hy0]
      simp [hφ]
    · rw [indicator_of_notMem hy]; exact bot_le
  ·
    rintro k g ⟨hg, hz, hm⟩
    refine ⟨w503291 k g hg hz, zeroX k g hz, lt_of_le_of_lt ?_ hm⟩
    refine lintegral_mono fun ξ => ?_
    beta_reduce
    rw [tsum_subtype (V.v288850 ξ) (fun x => ‖X' k g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))),
      tsum_subtype (V₀.v288850 ξ) (fun x => ‖g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)))]
    conv_lhs => rw [← (E k).toEquiv.tsum_eq]
    refine ENNReal.tsum_le_tsum fun y => ?_
    by_cases hy : (E k).toEquiv y ∈ V.v288850 ξ
    · rw [indicator_of_mem hy]
      simp only [Homeomorph.coe_toEquiv, w931580, Homeomorph.symm_apply_apply]
      by_cases hy0 : y ∈ Ω₀
      · have hy' : y ∈ V₀.v288850 ξ := ⟨hy0, by simpa [hp] using hy.2⟩
        rw [indicator_of_mem hy']
        simp [hφ]
      · simp [hz y hy0]
    · rw [indicator_of_notMem hy]; exact bot_le

end w439130.w705092.Core.w528820
