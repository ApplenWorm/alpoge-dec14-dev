module
public import P.M86551
public import P.M49041
public import P.M99488

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual
namespace w506709
open Module

variable {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra w687479 F]
  {a : L →+* w687479} {ψ : K →+* F}

abbrev v538031 (ψ : K →+* F) {L₃ : Type} [Field L₃] (a₃ : L₃ →+* w687479) : Subfield F :=
  Subfield.closure (Set.range ψ ∪ algebraMap w687479 F '' Set.range a₃)

def w931726 (ψ : K →+* F) {L₃ : Type} [Field L₃] (a₃ : L₃ →+* w687479) : L₃ →+* v538031 ψ a₃ :=
  ((algebraMap w687479 F).comp a₃).codRestrict _ fun x =>
    Subfield.subset_closure (Or.inr ⟨a₃ x, ⟨x, rfl⟩, rfl⟩)

def w464690 (ψ : K →+* F) {L₃ : Type} [Field L₃] (a₃ : L₃ →+* w687479) : K →+* v538031 ψ a₃ :=
  ψ.codRestrict _ fun x => Subfield.subset_closure (Or.inl ⟨x, rfl⟩)

theorem w044181 {L₃ : Type} [Field L₃] (a₃ : L₃ →+* w687479) (x : L₃) :
    (w931726 ψ a₃ x : F) = algebraMap w687479 F (a₃ x) := rfl

theorem w769655 (hψ : w475692 a ψ) {L₃ : Type} [Field L₃] [Algebra L L₃]
    [FiniteDimensional L L₃] (a₃ : L₃ →+* w687479) (h₃ : a₃.comp (algebraMap L L₃) = a) :
    w765773 (algebraMap L L₃) (algebraMap L K) (w931726 ψ a₃) (w464690 ψ a₃) := by
  refine w681870.w217716.w796349.w369136 _ _
    (w019208 hψ) ?_ ?_
  · ext l
    change algebraMap w687479 F (a₃ (algebraMap L L₃ l)) = ψ (algebraMap L K l)
    rw [← RingHom.comp_apply a₃, h₃]
    exact (RingHom.congr_fun hψ.1 l).symm
  · refine eq_top_iff.2 ((w964566
      (Set.range ψ ∪ algebraMap w687479 F '' Set.range a₃)).symm.le.trans (Subfield.closure_mono ?_))
    rintro z (⟨x, hx⟩ | ⟨c, ⟨y, rfl⟩, hc⟩)
    · exact Or.inr ⟨x, Subtype.ext hx⟩
    · exact Or.inl ⟨y, Subtype.ext hc⟩

theorem w472235 (hψ : w475692 a ψ) {L' K' : Type} [Field L'] [NumberField L'] [Field K']
    [Algebra L' K'] [Algebra K K'] (b : L →+* L') (a' : L' →+* w687479) (hab : a'.comp b = a)
    (h₁ : w765773 b (algebraMap L K) (algebraMap L' K') (algebraMap K K'))
    (M : IntermediateField ℚ w687479) [FiniteDimensional ℚ M] (haM : ∀ l, a' l ∈ M) :
    ∃ f : K' →+* v538031 ψ (algebraMap M w687479),
      f.comp (algebraMap K K') = w464690 ψ (algebraMap M w687479) ∧
        w765773 (a'.codRestrict M haM) (algebraMap L' K')
          (w931726 ψ (algebraMap M w687479)) f := by
  letI : Algebra L L' := b.toAlgebra
  haveI : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  letI : Algebra L M := ((a'.codRestrict M haM).comp b).toAlgebra
  haveI : FiniteDimensional L M := Module.Finite.of_restrictScalars_finite ℚ L M
  have h₂ :=
    w769655 hψ (algebraMap M w687479) (RingHom.ext fun l => RingHom.congr_fun hab l)
  refine w681870.w654503.w134526 (a'.codRestrict M haM) _ _ h₁ h₂ ?_
  letI : Algebra L' M := (a'.codRestrict M haM).toAlgebra
  exact Module.Finite.of_restrictScalars_finite ℚ L' M

theorem w214666 (a' : L →+* w687479) (T : Finset w687479) :
    ∃ M : IntermediateField ℚ w687479, FiniteDimensional ℚ M ∧ (∀ l, a' l ∈ M) ∧ ∀ c ∈ T, c ∈ M := by
  let f : L →ₐ[ℚ] w687479 := a'.toRatAlgHom
  haveI : FiniteDimensional ℚ f.fieldRange :=
    (AlgEquiv.ofInjectiveField f).toLinearEquiv.finiteDimensional
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (T : Set w687479)) :=
    IntermediateField.finiteDimensional_adjoin fun c _ => Algebra.IsIntegral.isIntegral c
  exact ⟨f.fieldRange ⊔ IntermediateField.adjoin ℚ (T : Set w687479), inferInstance,
    fun l => le_sup_left (α := IntermediateField ℚ w687479) ⟨l, rfl⟩,
    fun c hc =>
      le_sup_right (α := IntermediateField ℚ w687479) (IntermediateField.subset_adjoin ℚ _ hc)⟩

theorem w219654 (hψ : w475692 a ψ) {L' K' : Type} [Field L']
    [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'] (b : L →+* L') (a' : L' →+* w687479)
    (hab : a'.comp b = a)
    (h₁ : w765773 b (algebraMap L K) (algebraMap L' K') (algebraMap K K')) (ψ' : K' →+* F)
    (hK : ψ'.comp (algebraMap K K') = ψ)
    (hL : ψ'.comp (algebraMap L' K') = (algebraMap w687479 F).comp a')
    {n : ℕ} {y : Fin n → K'} (hy : LinearIndependent L' y) : LinearIndependent w687479 (ψ' ∘ y) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  obtain ⟨M, hM, haM, w998494⟩ := w214666 a' (Finset.univ.image g)
  obtain ⟨f, hfK, hf⟩ := w472235 hψ b a' hab h₁ M haM
  have w525059 : ∀ z, (f z : F) = ψ' z := by
    intro z
    have htop :
        z ∈ Subfield.closure (Set.range (algebraMap L' K') ∪ Set.range (algebraMap K K')) := by
      rw [h₁.2.2]; exact Subfield.mem_top z
    refine RingHom.eqOn_field_closure (f := (v538031 ψ (algebraMap M w687479)).subtype.comp f)
      (g := ψ') ?_ htop
    rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
    · change ((f.comp (algebraMap L' K') l : v538031 ψ (algebraMap M w687479)) : F) = _
      rw [hf.1]
      exact (RingHom.congr_fun hL l).symm
    · change ((f.comp (algebraMap K K') k : v538031 ψ (algebraMap M w687479)) : F) = _
      rw [hfK]
      exact (RingHom.congr_fun hK k).symm
  have hind := hf.2.1
  have e₁ : (algebraMap L' K').toAlgebra = ‹Algebra L' K'› := Algebra.algebra_ext _ _ fun _ => rfl
  rw [e₁] at hind
  letI : Algebra M (v538031 ψ (algebraMap M w687479)) := (w931726 ψ (algebraMap M w687479)).toAlgebra
  have hli := hind n y hy
  have hg' : ∑ i, algebraMap w687479 F (g i) * ψ' (y i) = 0 := by
    simpa [Algebra.smul_def] using hg
  have h0 := Fintype.linearIndependent_iff.1 hli (fun i => ⟨g i, w998494 _ (Finset.mem_image_of_mem g
    (Finset.mem_univ i))⟩) (Subtype.ext (by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra,
      w044181, w525059] using hg')) i
  exact congrArg Subtype.val h0

public theorem w592384 : w251403 := by
  intro L K F _ _ _ _ _ _ a ψ hψ
  refine ⟨fun S C => w698771 hψ S C, ?_⟩
  intro L' _ _ b a' hab
  letI : Algebra L L' := b.toAlgebra
  haveI : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  refine ⟨⟨v538031 ψ a', inferInstance, (w931726 ψ a').toAlgebra, (w464690 ψ a').toAlgebra,
    w769655 hψ a' hab⟩, ?_⟩
  intro K' _ _ _ h₁
  let M : IntermediateField ℚ w687479 := a'.toRatAlgHom.fieldRange
  haveI : FiniteDimensional ℚ M :=
    (AlgEquiv.ofInjectiveField a'.toRatAlgHom).toLinearEquiv.finiteDimensional
  have haM : ∀ l, a' l ∈ M := fun l => ⟨l, rfl⟩
  have w515705 : Set.range (algebraMap M w687479) = Set.range a' := by
    ext y
    constructor
    · rintro ⟨⟨y', l, hl⟩, rfl⟩
      exact ⟨l, hl⟩
    · rintro ⟨l, rfl⟩
      exact ⟨⟨a' l, haM l⟩, rfl⟩
  have w523915 : v538031 ψ (algebraMap M w687479) = v538031 ψ a' := by
    simp only [v538031, w515705]
  obtain ⟨f, hfK, hf⟩ := w472235 hψ b a' hab h₁ M haM
  set ψ' : K' →+* F := (v538031 ψ (algebraMap M w687479)).subtype.comp f with hψ'
  have hK' : ψ'.comp (algebraMap K K') = ψ :=
    RingHom.ext fun k => congrArg Subtype.val (RingHom.congr_fun hfK k)
  have hL' : ψ'.comp (algebraMap L' K') = (algebraMap w687479 F).comp a' :=
    RingHom.ext fun l => congrArg Subtype.val (RingHom.congr_fun hf.1 l)
  have hsurj : ∀ x (hx : x ∈ v538031 ψ (algebraMap M w687479)), ∃ z, f z = ⟨x, hx⟩ := by
    intro x hx
    have hmem : (⟨x, hx⟩ : v538031 ψ (algebraMap M w687479)) ∈ f.fieldRange := by
      refine Subfield.closure_le.2 (Set.union_subset ?_ ?_) (hf.2.2 ▸ Subfield.mem_top _)
      · rintro _ ⟨⟨m, l, hl⟩, rfl⟩
        refine ⟨algebraMap L' K' l, ?_⟩
        rw [← RingHom.comp_apply f, hf.1]
        exact congrArg (w931726 ψ (algebraMap M w687479)) (Subtype.ext hl)
      · rintro _ ⟨z, rfl⟩
        exact ⟨z, rfl⟩
    exact hmem
  refine ⟨ψ', ⟨hL', ?_, ?_⟩, hK', ?_⟩
  · have e₁ : (algebraMap L' K').toAlgebra = ‹Algebra L' K'› := Algebra.algebra_ext _ _ fun _ => rfl
    have e₂ : (algebraMap w687479 F).toAlgebra = ‹Algebra w687479 F› :=
      Algebra.algebra_ext _ _ fun _ => rfl
    rw [e₁, e₂]
    intro n y hy
    exact w219654 hψ b a' hab h₁ ψ' hK' hL' hy
  · refine top_unique (hψ.2.2 ▸ Subfield.closure_mono (Set.union_subset_union_right _ ?_))
    rintro _ ⟨k, rfl⟩
    exact ⟨algebraMap K K' k, RingHom.congr_fun hK' k⟩
  · rw [show Subfield.closure (Set.range ψ ∪ algebraMap w687479 F '' Set.range a') =
        v538031 ψ (algebraMap M w687479) from w523915.symm]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (f z).2
    · intro hx
      obtain ⟨z, hz⟩ := hsurj x hx
      exact ⟨z, congrArg Subtype.val hz⟩

end w506709
end w439130.w611278.Dual
