module
public import P.M16539
public import P.M32284
public import P.M49041
public import P.M99488

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870.w901816
open NumberField IsDedekindDomain Module

private lemma w235388 {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B]
    [Algebra A B] (v : HeightOneSpectrum (𝓞 A)) (Q : HeightOneSpectrum (𝓞 B)) (h : w886516 v Q) :
    Q.asIdeal.under (𝓞 A) = v.asIdeal := by
  ext x
  rw [Ideal.under, Ideal.mem_comap, ← HeightOneSpectrum.intValuation_lt_one_iff_mem,
    ← HeightOneSpectrum.intValuation_lt_one_iff_mem, ← HeightOneSpectrum.valuation_of_algebraMap (K := B),
    ← HeightOneSpectrum.valuation_of_algebraMap (K := A)]
  exact h x

theorem w957819 : w796360 := by
  intro L K _ _ _ _ L₁ K₁ _ _ _ _ _ _ L₃ K₃ _ _ _ _ _ _ _ _ _ w w₁ w₃ halg hK₁ hinj hadj hw₁ hw₃
  classical
  have w563765 := w235388 w w₁ hw₁
  obtain ⟨F, _, _, ι, ι₂, w₄, e₀, hι, w812807, he₀, w472461⟩ :=
    w304846.w986395 (K := L) (L := L₁) w w₁ w563765 (L'' := L₃) w₃ hw₃
  have w067769 : ∀ x : K, IsIntegral L x → x ∈ Set.range (algebraMap L K) := fun x hx => halg x hx.isAlgebraic
  letI : Algebra L₁ F := ι₂.toAlgebra
  obtain ⟨w241775, _, _, _, _, _, _, κ, -, w616101, w429160, w709706⟩ :=
    w304846.w753737 (K := L) (L := L₁) (algebraMap K K₁) hK₁ w067769 hadj ι ι₂ hι
  letI : Algebra L F := (ι₂.comp (algebraMap L L₁)).toAlgebra
  haveI : IsScalarTower L L₁ F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional L F := Module.Finite.of_restrictScalars_finite ℚ L F
  haveI : FiniteDimensional L₁ F := Module.Finite.of_restrictScalars_finite ℚ L₁ F
  set φ : K →+* w241775 := (algebraMap K₁ w241775).comp (algebraMap K K₁) with hφ
  have hL₁ : ∀ l : L₁, algebraMap K₁ w241775 (algebraMap L₁ K₁ l) = algebraMap F w241775 (ι₂ l) := fun l => by
    rw [← IsScalarTower.algebraMap_apply L₁ K₁ w241775, IsScalarTower.algebraMap_apply L₁ F w241775]
    rfl
  have hgen : Subfield.closure (Set.range (algebraMap F w241775) ∪ Set.range φ) = ⊤ := by
    have hle : Subfield.closure (Set.range (algebraMap L₁ K₁) ∪ Set.range (algebraMap K K₁)) ≤
        (Subfield.closure (Set.range (algebraMap F w241775) ∪ Set.range φ)).comap (algebraMap K₁ w241775) := by
      rw [Subfield.closure_le]
      rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
      · exact Subfield.subset_closure (Or.inl ⟨ι₂ l, (hL₁ l).symm⟩)
      · exact Subfield.subset_closure (Or.inr ⟨k, rfl⟩)
    rw [hK₁.2.2] at hle
    have hsub : Set.range (algebraMap K₁ w241775) ⊆ Subfield.closure (Set.range (algebraMap F w241775) ∪ Set.range φ) := by
      rintro _ ⟨y, rfl⟩
      exact hle (Subfield.mem_top y)
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ IntermediateField.adjoin F (Set.range (algebraMap K₁ w241775)) := by
      rw [w616101]
      trivial
    rw [← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield] at hz
    exact (Subfield.closure_le.2 (Set.union_subset (fun x hx => Subfield.subset_closure (Or.inl hx)) hsub)) hz
  have hpq : (algebraMap F w241775).comp (algebraMap L F) = φ.comp (algebraMap L K) := by
    ext x
    have h1 := RingHom.congr_fun hK₁.1 x
    simp only [RingHom.comp_apply] at h1
    simp only [RingHom.comp_apply, φ, h1, hL₁]
    rfl
  have hc1 : w765773 ((algebraMap L₁ F).comp (algebraMap L L₁)) (algebraMap L K) (algebraMap F w241775) φ :=
    w217716.w796349.w369136 (algebraMap F w241775) φ halg hpq hgen
  obtain ⟨f, w525059, hfc⟩ := w654503.w134526 (K := L) (L := L₁) (algebraMap L₁ F) (algebraMap F w241775) φ
    hK₁ hc1 inferInstance
  have hfeq : f = algebraMap K₁ w241775 := by
    apply RingHom.eq_of_eqOn_subfield_top
    rw [← hK₁.2.2]
    apply RingHom.eqOn_field_closure
    rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
    · have h1 := RingHom.congr_fun hfc.1 l
      simp only [RingHom.comp_apply] at h1
      rw [h1, hL₁]
      rfl
    · have h1 := RingHom.congr_fun w525059 k
      simp only [RingHom.comp_apply] at h1
      exact h1
  rw [hfeq] at hfc
  letI : Algebra L₃ F := ι.toAlgebra
  letI : Algebra K w241775 := φ.toAlgebra
  letI : Algebra K₃ w241775 := κ.toAlgebra
  letI : Algebra L₃ w241775 := ((algebraMap F w241775).comp ι).toAlgebra
  have w728884 : w886516 w₃ w₄ := by
    intro c
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    have hc' : ι c ≠ 0 := (_root_.map_ne_zero _).2 hc
    change w₄.valuation F (ι c) < 1 ↔ _
    rw [v331342 _ hc', v331342 _ hc, w472461 c]
    have he : (0 : ℤ) < e₀ := by exact_mod_cast he₀
    constructor
    · intro h
      by_contra h'
      push_neg at h'
      nlinarith
    · intro h
      positivity
  exact ⟨F, w241775, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    IsScalarTower.of_algebraMap_eq fun x => (hι x).symm, inferInstance, inferInstance,
    IsScalarTower.of_algebraMap_eq fun _ => rfl, IsScalarTower.of_algebraMap_eq fun _ => rfl,
    IsScalarTower.of_algebraMap_eq fun x => (w709706 x).symm, IsScalarTower.of_algebraMap_eq fun x => (w429160 x).symm,
    w₄, fun c => w812807 c, w728884, hc1, hfc⟩

end w439130.w611278.w681870.w901816
