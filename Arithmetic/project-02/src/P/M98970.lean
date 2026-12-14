import P.M92561

noncomputable section

open MvPolynomial w439130.V w439130.V.w052580 NumberField Module Height
open w439130.w733592.w244784 w439130.w733592.w753478

namespace w439130.w633140

theorem w565121 {L K : Type} [Field L] [Field K] [Algebra L K] {p : ℕ} (E : IntermediateField L K)
    (τ : Fin p → E) (hE : w502629 L E p) (hτ : AlgebraicIndependent L fun a => (τ a : K)) (a : E) :
    IsAlgebraic (IntermediateField.adjoin L (Set.range fun a => (τ a : K))) (a : K) := by
  obtain ⟨s, hs⟩ := hE
  have w355395 : AlgebraicIndependent L τ := AlgebraicIndependent.of_comp E.val hτ
  have hb : IsTranscendenceBasis L τ :=
    w355395.isTranscendenceBasis_of_trdeg_le_of_finite hs.cardinalMk_eq_trdeg.ge
  have halg := hb.isAlgebraic_field.isAlgebraic a
  set B := IntermediateField.adjoin L (Set.range fun a => (τ a : K))
  have hmem : ∀ x : IntermediateField.adjoin L (Set.range τ), ((x : E) : K) ∈ B := fun x => by
    have h1 := (IntermediateField.map_mem_map (S := IntermediateField.adjoin L (Set.range τ)) (f := E.val)).2 x.2
    rwa [IntermediateField.adjoin_map, ← Set.range_comp] at h1
  let φ : IntermediateField.adjoin L (Set.range τ) →+* B :=
    (E.val.toRingHom.comp (algebraMap _ E)).codRestrict B hmem
  exact halg.ringHom_of_comp_eq φ E.val.toRingHom φ.injective (by ext; rfl)

theorem w475743 : v745445 → w753812 := by
  classical
  intro w663608 L K _ _ _ _ X Δ p m E τ f T₀ hE w423081
  set w786875 : Fin p → K := fun a => (τ a : K) with w855932
  set w413455 : Fin (p + 1) → K := fun i => (f i : K) with hfK
  have w909681 : Δ.v684650.w778047 m w786875 w413455 := w423081
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  have w120204 := w733592.w328344 w733592.v673066 w733592.w928879
  have w310331 := w733592.w812167 w733592.w276118 w733592.w759731 w120204
  obtain ⟨hτ, -, -⟩ := w120204 L K X Δ.v684650 p m w786875 w413455 w909681
  obtain ⟨D, r', u, G, w400965, S, C₁, hD, hu, w736210, w845738⟩ := w310331 L K X Δ.v684650 p m w786875 w413455 w909681
  obtain ⟨w029106, hg⟩ := w546738 Δ.v684650 w909681
  have hsub : IntermediateField.adjoin L (Set.range w786875 ∪ Set.range w413455) ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (τ i).2
    · exact (f i).2
  let T₁ : Finset K := Finset.univ.image w413455 ∪ T₀.image (fun a : E => (a : K)) ∪ w400965
  obtain ⟨A₁, hA₁⟩ := w663608 L K (Set.range w786875) T₁
  obtain ⟨A₂, hA₂⟩ := w663608 L K (Set.range w786875 ∪ Set.range w413455) w400965
  set kf : IntermediateField ℚ L := IntermediateField.adjoin ℚ ((A₁ ∪ A₂ ∪ S : Finset L) : Set L) with hkf
  haveI : CharZero kf := charZero_of_injective_algebraMap (algebraMap ℚ kf).injective
  have hk : (⊤ : IntermediateField ℚ kf).FG :=
    IntermediateField.fg_top_iff.2 (IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_finset _))
  have w734184 : ∀ a ∈ A₁ ∪ A₂ ∪ S, a ∈ kf := fun a ha => IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.2 ha)
  have hrange : ∀ a ∈ A₁ ∪ A₂ ∪ S, a ∈ Set.range (algebraMap kf L) := fun a ha => ⟨⟨a, w734184 a ha⟩, rfl⟩
  have w887158 := hA₁ kf fun a ha => hrange a (by simp [ha])
  have w733179 := hA₂ kf fun a ha => hrange a (by simp [ha])
  obtain ⟨r, t, ht⟩ := w733592.w254250.w951753 hk
  have hinj : Function.Injective (algebraMap kf L) := (algebraMap kf L).injective
  have w155722 : ∀ a : E, IsAlgebraic (IntermediateField.adjoin L (Set.range w786875)) (a : K) :=
    w565121 E τ hE hτ
  have w225403 : ∀ a ∈ T₁, a ∈ E := by
    intro a ha
    simp only [T₁, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ha
    rcases ha with (⟨i, rfl⟩ | ⟨b, -, rfl⟩) | ha
    · exact (f i).2
    · exact b.2
    · exact hsub (w736210 a ha)
  have w264850 : ∀ a ∈ T₁, IsAlgebraic (IntermediateField.adjoin kf (Set.range w786875)) a := fun a ha =>
    (w887158 a ha).2 (w155722 ⟨a, w225403 a ha⟩)
  let D' : Fin p → Derivation kf K K := fun a => (D a).restrictScalars kf
  let S' : Finset kf := S.subtype (· ∈ kf)
  let w284486 : Finset K := T₀.image (fun a : E => (a : K)) ∪ w400965
  have w386822 : w284486 ⊆ T₁ := by
    intro a ha
    simp only [w284486, T₁, Finset.mem_union] at ha ⊢
    tauto
  obtain ⟨G₀', w634345, w715160, hFH⟩ := w556089 kf K p m r r' w786875 w413455 t D' u S' w284486 hk ht
    (hτ.restrictScalars hinj) w029106 (hg.restrictScalars hinj)
    (fun i => w264850 _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
    (fun a i => hD a i)
    (fun b => ⟨(hu b).1, fun i => (w733179 _ ((hu b).2 i)).1 (w736210 _ ((hu b).2 i))⟩)
    (fun a ha => w264850 a (w386822 ha))
  have w983016 : IntermediateField.adjoin kf (Set.range w786875 ∪ Set.range w413455) ≤ E.restrictScalars kf := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (τ i).2
    · exact (f i).2
  have w282808 : ∀ a ∈ G₀', a ∈ E := fun a ha =>
    (w715160 a ha).elim (fun h => w225403 a (w386822 h)) fun h => w983016 h
  refine ⟨r, fun i => (t i : L), G, G₀'.subtype (· ∈ E), ht.1.map' (f := kf.val) Subtype.val_injective,
    fun a ha => Finset.mem_subtype.2 (w634345 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))),
    fun d => ?_⟩
  obtain ⟨C, hC⟩ := hFH C₁ d
  refine ⟨C, fun F _ _ z T hd w554030 w630345 hq w926297 a ha => ?_⟩
  have hz : ∀ a ∈ G₀', a ∈ z.A := fun a ha => w630345 ⟨a, w282808 a ha⟩ (Finset.mem_subtype.2 ha)
  have hB : 0 ≤ ∑ c ∈ T, logHeight₁ c := Finset.sum_nonneg fun c _ => zero_le_logHeight₁ c
  have w956764 : ∑ c ∈ S', logHeight₁ (z.val (algebraMap kf K c)) =
      ∑ c ∈ S, logHeight₁ (z.val (algebraMap L K c)) :=
    Finset.sum_subtype_of_mem (fun c => logHeight₁ (z.val (algebraMap L K c))) fun c hc => w734184 c (by simp [hc])
  obtain ⟨a', b', hab⟩ := w845738 F z T w554030 (fun a ha => hz a (w634345 (Finset.mem_union_right _ ha))) w926297
  exact hC F z _ hd hB hz hq ⟨a', b', by rw [w956764]; exact hab⟩ a (Finset.mem_subtype.1 ha)

end w439130.w633140
