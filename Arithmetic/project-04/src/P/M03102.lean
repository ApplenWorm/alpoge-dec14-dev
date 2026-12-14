import P.M43332

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

section Splitting
variable {E B ι : Type*} [TopologicalSpace E] [TopologicalSpace B] {q : E → B} {O : Set B} {σ : ι → B → E}

structure w964126 (q : E → B) (O : Set B) (σ : ι → B → E) : Prop where
  isOpen : IsOpen O
  continuousOn_proj : ContinuousOn q (q ⁻¹' O)
  continuousOn : ∀ i, ContinuousOn (σ i) O
  isOpen_image : ∀ i, IsOpen (σ i '' O)
  bijOn : ∀ b ∈ O, BijOn (fun i => σ i b) univ (q ⁻¹' {b})

theorem w964126.v055241 (h : w964126 q O σ) (i : ι) {b : B} (hb : b ∈ O) : q (σ i b) = b :=
  (h.bijOn b hb).mapsTo (mem_univ i)

theorem w964126.v415167 (h : w964126 q O σ) : q ⁻¹' O = ⋃ i, σ i '' O := by
  ext x
  simp only [mem_preimage, mem_iUnion, mem_image]
  constructor
  · intro hx
    obtain ⟨i, -, hi⟩ := (h.bijOn _ hx).surjOn (show x ∈ q ⁻¹' {q x} from rfl)
    exact ⟨i, q x, hx, hi⟩
  · rintro ⟨i, b, hb, rfl⟩
    rwa [h.v055241 i hb]

private theorem w964126.w886041 (h : w964126 q O σ) (i : ι) {O' : Set B} (w494166 : IsOpen O')
    (hs : O' ⊆ O) : IsOpen (σ i '' O') := by
  have e : σ i '' O' = σ i '' O ∩ q ⁻¹' O' := by
    ext x
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨⟨b, hs hb, rfl⟩, by rwa [mem_preimage, h.v055241 i (hs hb)]⟩
    · rintro ⟨⟨b, hb, rfl⟩, hx⟩
      exact ⟨b, by rwa [mem_preimage, h.v055241 i hb] at hx, rfl⟩
  rw [e]
  refine (h.continuousOn_proj.mono ?_).isOpen_inter_preimage (h.isOpen_image i) w494166
  rw [h.v415167]
  exact subset_iUnion (fun i => σ i '' O) i

theorem w964126.mono (h : w964126 q O σ) {O' : Set B} (w494166 : IsOpen O') (hs : O' ⊆ O) :
    w964126 q O' σ :=
  ⟨w494166, h.continuousOn_proj.mono (preimage_mono hs), fun i => (h.continuousOn i).mono hs,
    fun i => h.w886041 i w494166 hs, fun b hb => h.bijOn b (hs hb)⟩

theorem w964126.w557197 (h : w964126 q O σ) (i : ι) {b : B} (hb : b ∈ O) :
    ∀ᶠ x in 𝓝 (σ i b), q x ∈ O ∧ σ i (q x) = x := by
  filter_upwards [(h.isOpen_image i).mem_nhds ⟨b, hb, rfl⟩]
  rintro _ ⟨c, hc, rfl⟩
  rw [h.v055241 i hc]
  exact ⟨hc, rfl⟩

theorem w964126.w976565 (h : w964126 q O σ) {b : B} (hb : b ∈ O) :
    IsEvenlyCovered q b (q ⁻¹' {b}) := by
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have hmem (z : O × ι) : σ z.2 z.1 ∈ q ⁻¹' O := by
    rw [mem_preimage, h.v055241 z.2 z.1.2]
    exact z.1.2
  let G : O × ι → q ⁻¹' O := fun z => ⟨σ z.2 z.1, hmem z⟩
  have hbij : Function.Bijective G := by
    constructor
    · rintro ⟨⟨c, hc⟩, i⟩ ⟨⟨c', hc'⟩, j⟩ e
      have e' : σ i c = σ j c' := congrArg Subtype.val e
      obtain rfl : c = c' := by rw [← h.v055241 i hc, e', h.v055241 j hc']
      rw [(h.bijOn c hc).injOn (mem_univ i) (mem_univ j) e']
    · rintro ⟨x, hx⟩
      obtain ⟨i, -, hi⟩ := (h.bijOn _ hx).surjOn (show x ∈ q ⁻¹' {q x} from rfl)
      exact ⟨(⟨q x, hx⟩, i), Subtype.ext hi⟩
  have hcont : Continuous G := by
    refine Continuous.subtype_mk (continuous_prod_of_discrete_right.mpr fun i => ?_) _
    exact continuousOn_iff_continuous_domRestrict.mp (h.continuousOn i)
  have hopen : IsOpenMap G := by
    refine isOpenMap_prod_of_discrete_right.mpr fun i V hV => ?_
    have e : (fun c : O => G (c, i)) '' V = Subtype.val ⁻¹' (σ i '' (Subtype.val '' V)) := by
      ext x
      simp only [mem_image, mem_preimage, exists_exists_and_eq_and, G, Subtype.ext_iff]
    rw [e]
    exact (h.w886041 i (h.isOpen.isOpenMap_subtype_val V hV)
      (Subtype.coe_image_subset O V)).preimage continuous_subtype_val
  let H : O × ι ≃ₜ q ⁻¹' O := (Equiv.ofBijective G hbij).toHomeomorphOfContinuousOpen hcont hopen
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := ι) ⟨inferInstance, O, hb, h.isOpen, ?_, H.symm, fun x => ?_⟩
  · rw [h.v415167]
    exact isOpen_iUnion h.isOpen_image
  · obtain ⟨z, rfl⟩ := H.surjective x
    rw [H.symm_apply_apply]
    exact (h.v055241 z.2 z.1.2).symm

theorem w242501 {S : Set B} (h : IsCoveringMapOn q S) {b : B} (hb : b ∈ S) :
    ∃ (O : Set B) (σ : q ⁻¹' {b} → B → E), b ∈ O ∧ w964126 q O σ ∧ ∀ x, σ x b = x := by
  classical
  obtain ⟨hd, O, hbO, hO, w966650, H, hH⟩ := h b hb
  have hx (x : q ⁻¹' {b}) : x.1 ∈ q ⁻¹' O := by
    rw [mem_preimage, (x.2 : q x = b)]
    exact hbO
  have hq (z : O × q ⁻¹' {b}) : q (H.symm z) = z.1 := by rw [← hH, H.apply_symm_apply]
  let j : q ⁻¹' {b} → q ⁻¹' {b} := fun x => (H ⟨x, hx x⟩).2
  have hj (x : q ⁻¹' {b}) : H.symm (⟨b, hbO⟩, j x) = ⟨x, hx x⟩ := by
    rw [H.symm_apply_eq]
    exact Prod.ext (Subtype.ext ((hH ⟨x, hx x⟩).trans (x.2 : q x = b)).symm) rfl
  let σ : q ⁻¹' {b} → B → E := fun x c => if hc : c ∈ O then H.symm (⟨c, hc⟩, j x) else x
  have hσ (x : q ⁻¹' {b}) (c : O) : σ x c = H.symm (c, j x) := dite_eq_left c.2
  refine ⟨O, σ, hbO, ⟨hO, ?_, fun x => ?_, fun x => ?_,
    fun c hc => ⟨fun x _ => ?_, fun x _ y _ e => ?_, fun y hy => ?_⟩⟩, fun x => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (continuous_fst.comp H.continuous)).congr hH
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (H.symm.continuous.comp (continuous_id.prodMk continuous_const))).congr
      fun c => (hσ x c).symm
  · have e : σ x '' O = Subtype.val '' (H.symm '' (univ ×ˢ {j x})) := by
      ext y
      constructor
      · rintro ⟨c, hc, rfl⟩
        exact ⟨_, ⟨(⟨c, hc⟩, j x), ⟨mem_univ _, rfl⟩, rfl⟩, (hσ x ⟨c, hc⟩).symm⟩
      · rintro ⟨_, ⟨⟨c, i⟩, ⟨-, hi⟩, rfl⟩, rfl⟩
        obtain rfl : i = j x := hi
        exact ⟨c, c.2, hσ x c⟩
    rw [e]
    exact w966650.isOpenMap_subtype_val _ (H.symm.isOpenMap _ (isOpen_univ.prod (isOpen_discrete _)))
  · exact (congrArg q (hσ x ⟨c, hc⟩)).trans (hq _)
  · have e₁ := H.symm.injective (Subtype.ext ((hσ x ⟨c, hc⟩).symm.trans (Eq.trans e (hσ y ⟨c, hc⟩))))
    have e₂ := hj x
    rw [(Prod.mk.inj e₁).2, hj y] at e₂
    exact Subtype.ext (Subtype.mk.inj e₂).symm
  · have w598112 : y ∈ q ⁻¹' O := by
      rw [mem_preimage, (hy : q y = c)]
      exact hc
    refine ⟨⟨H.symm (⟨b, hbO⟩, (H ⟨y, w598112⟩).2), hq _⟩, mem_univ _, (hσ _ ⟨c, hc⟩).trans ?_⟩
    have e : H ⟨y, w598112⟩ = (⟨c, hc⟩, (H ⟨y, w598112⟩).2) := Prod.ext (Subtype.ext ((hH _).trans hy)) rfl
    simp only [j, Subtype.coe_eta, H.apply_symm_apply, ← e, H.symm_apply_apply]
  · exact (hσ x ⟨b, hbO⟩).trans (congrArg Subtype.val (hj x))

end Splitting

theorem w498878 {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X n} (hΔ : U.Δ ≠ 0)
    (w976298 : ∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ≠ 0) (hp : ContinuousOn U.p U.Ω)
    (h : ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → ∃ (ι : Type) (_ : Finite ι) (O : Set (v506607 n)) (σ : ι → v506607 n → X),
      IsOpen O ∧ ξ ∈ O ∧ (∀ i, U.w166675 O (σ i)) ∧ (∀ i, ∀ ζ ∈ O, ∀ᶠ x in 𝓝[U.Ω] (σ i ζ), σ i (U.p x) = x) ∧
        ∀ ζ ∈ O, BijOn (fun i => σ i ζ) univ (U.v288850 ζ)) : U.w169128 := by
  classical
  have hc : Continuous (U.Ω.domRestrict U.p) := continuousOn_iff_continuous_domRestrict.mp hp
  refine ⟨hΔ, w976298, fun ξ hξ => ?_, fun ξ => ?_⟩
  · obtain ⟨ι, -, O, σ, hO, w509855, hs, hinv, hb⟩ := h ξ hξ
    let τ : ι → v506607 n → U.Ω := fun i ζ =>
      if hζ : ζ ∈ O then ⟨σ i ζ, ((hs i).2.2 ζ hζ).1⟩ else ⟨σ i ξ, ((hs i).2.2 ξ w509855).1⟩
    have hτ (i : ι) {ζ : v506607 n} (hζ : ζ ∈ O) : (τ i ζ : X) = σ i ζ := congrArg Subtype.val (dite_eq_left hζ)
    refine w964126.w976565 (σ := τ) ⟨hO, hc.continuousOn, fun i => ?_, fun i => ?_,
      fun ζ hζ => ⟨fun i _ => ?_, fun i _ k _ e => ?_, fun x hx => ?_⟩⟩ w509855
    · exact IsInducing.subtypeVal.continuousOn_iff.mpr ((hs i).2.1.congr fun ζ hζ => hτ i hζ)
    · rw [isOpen_iff_mem_nhds]
      rintro _ ⟨ζ, hζ, rfl⟩
      have h₁ := hinv i ζ hζ
      rw [← hτ i hζ, nhdsWithin_eq_map_subtype_coe (τ i ζ).2, eventually_map] at h₁
      have h₂ : U.Ω.domRestrict U.p (τ i ζ) ∈ O := by
        change U.p (τ i ζ) ∈ O
        rwa [hτ i hζ, ((hs i).2.2 ζ hζ).2]
      filter_upwards [h₁, hc.continuousAt.preimage_mem_nhds (hO.mem_nhds h₂)] with x e hx
      exact ⟨U.p x, hx, Subtype.ext ((hτ i hx).trans e)⟩
    · change U.p (τ i ζ) = ζ
      rw [hτ i hζ, ((hs i).2.2 ζ hζ).2]
    · exact (hb ζ hζ).injOn (mem_univ i) (mem_univ k)
        ((hτ i hζ).symm.trans ((congrArg Subtype.val e).trans (hτ k hζ)))
    · obtain ⟨i, -, hi⟩ := (hb ζ hζ).surjOn (show x.1 ∈ U.v288850 ζ from ⟨x.2, hx⟩)
      exact ⟨i, mem_univ i, Subtype.ext ((hτ i hζ).trans hi)⟩
  · by_cases hξ : MvPolynomial.eval ξ U.Δ = 0
    · refine (finite_empty).subset fun x hx => w976298 x hx.1 ?_
      rwa [(hx.2 : U.p x = ξ)]
    · obtain ⟨ι, _, O, σ, -, w509855, -, -, hb⟩ := h ξ hξ
      rw [← (hb ξ w509855).image_eq]
      exact finite_univ.image _

end w439130.w705092.v776857
