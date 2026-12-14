import P.M25736

noncomputable section

namespace w439130.w893729.Scheme

open Module w902588 IntermediateField NumberField w848704 w285463 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace w620443

open CategoryTheory TopologicalSpace

theorem v108557 {F : Type} [Field F] (O : ValuationSubring F) [IsDiscreteValuationRing O] :
    ∃ ϖ : O, IsLocalization.Away ϖ F := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  refine ⟨ϖ, ?_⟩
  have hinj : Function.Injective (algebraMap O F) := IsFractionRing.injective O F
  have w713276 : algebraMap O F ϖ ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap O F), hinj.eq_iff]; exact hϖ.ne_zero
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    simp only [map_pow]
    exact (Ne.isUnit w713276).pow n
  · intro z
    obtain ⟨⟨a, b⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors O) z
    have hb : (b : O) ≠ 0 := nonZeroDivisors.ne_zero b.2
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb hϖ
    refine ⟨⟨a * ↑u⁻¹, ⟨ϖ ^ n, n, rfl⟩⟩, ?_⟩
    simp only at hz ⊢
    rw [hu, map_mul] at hz
    rw [map_mul, ← hz]
    have hu1 : algebraMap O F (↑u : O) * algebraMap O F (↑u⁻¹ : O) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    linear_combination (-(z * algebraMap O F (ϖ ^ n))) * hu1
  · intro x y hxy
    exact ⟨1, by rw [hinj hxy]⟩

theorem w063177 {F : Type} [Field F] (O : ValuationSubring F) [IsDiscreteValuationRing O] :
    IsOpenImmersion (spec O.subtype) := by
  obtain ⟨ϖ, _⟩ := v108557 O
  exact IsOpenImmersion.of_isLocalization (S := F) ϖ

theorem w177126 {F : Type} [Field F] (O : ValuationSubring F) (q : Spec (.of F)) :
    ((spec O.subtype) q).asIdeal = ⊥ := by
  have hq : (q : PrimeSpectrum F).asIdeal = ⊥ :=
    @Ideal.eq_bot_of_prime _ _ _ (q : PrimeSpectrum F).isPrime
  change Ideal.comap O.subtype (q : PrimeSpectrum F).asIdeal = ⊥
  rw [hq]
  exact Ideal.comap_bot_of_injective _ Subtype.val_injective

theorem gen {X : Scheme.{0}} [IrreducibleSpace X] (x : X) : genericPoint X ⤳ x :=
  (genericPoint_spec X).specializes trivial

theorem v044035 : w287384 := by
  intro F _ C O _ 𝒳 _ t i h
  have hi : IsOpenImmersion i :=
    CategoryTheory.MorphismProperty.of_isPullback (P := @IsOpenImmersion) h.flip (w063177 O)
  have hiso : ∀ x, IsIso (i.stalkMap x) := (IsOpenImmersion.iff_isIso_stalkMap.mp hi).2
  have hg : i (genericPoint C.X) = genericPoint 𝒳 := genericPoint_eq_of_isOpenImmersion i
  have h1 : i (genericPoint C.X) ⤳ genericPoint 𝒳 := (Inseparable.of_eq hg).specializes
  have h2 : genericPoint 𝒳 ⤳ i (genericPoint C.X) := (Inseparable.of_eq hg).specializes'
  have := hiso (genericPoint C.X)
  let φ : 𝒳.presheaf.stalk (genericPoint 𝒳) ⟶ C.X.presheaf.stalk (genericPoint C.X) :=
    𝒳.presheaf.stalkSpecializes h1 ≫ i.stalkMap (genericPoint C.X)
  let ψ : C.X.presheaf.stalk (genericPoint C.X) ⟶ 𝒳.presheaf.stalk (genericPoint 𝒳) :=
    inv (i.stalkMap (genericPoint C.X)) ≫ 𝒳.presheaf.stalkSpecializes h2
  let I : 𝒳.presheaf.stalk (genericPoint 𝒳) ≅ C.X.presheaf.stalk (genericPoint C.X) :=
    ⟨φ, ψ, by simp [φ, ψ],
      by simp [φ, ψ]⟩
  let e : 𝒳.functionField ≃+* C.field := I.commRingCatIsoToRingEquiv
  refine ⟨e, fun a => ?_, fun x f => ?_, fun y hy => ?_⟩
  · have key : (Scheme.ΓSpecIso (.of O)).inv ≫ t.appTop ≫
        𝒳.presheaf.germ ⊤ (genericPoint 𝒳) (Opens.mem_top _) ≫ φ =
        CommRingCat.ofHom O.subtype ≫ (Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appTop ≫
          C.X.presheaf.germ ⊤ (genericPoint C.X) (Opens.mem_top _) := by
      simp only [φ]
      rw [TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap]
      change _ ≫ t.appTop ≫ i.appTop ≫ C.X.presheaf.germ ⊤ _ (Opens.mem_top _) = _
      rw [← Scheme.Hom.comp_appTop_assoc, h.w, Scheme.Hom.comp_appTop_assoc,
        ← Scheme.ΓSpecIso_inv_naturality_assoc]
    exact CategoryTheory.ConcreteCategory.congr_hom key a
  · have w362322 : 𝒳.presheaf.stalkSpecializes (gen (i x)) ≫ φ =
        i.stalkMap x ≫ C.X.presheaf.stalkSpecializes (gen x) := by
      simp only [φ]
      rw [← Category.assoc, TopCat.Presheaf.stalkSpecializes_comp,
        Scheme.Hom.stalkSpecializes_stalkMap i _ _ (gen x)]
    have comm : ∀ s, e ((𝒳.presheaf.stalkSpecializes (gen (i x))).hom s) =
        (C.X.presheaf.stalkSpecializes (gen x)).hom ((i.stalkMap x).hom s) :=
      fun s => CategoryTheory.ConcreteCategory.congr_hom w362322 s
    have := hiso x
    simp only [w285463.w461946, RingHom.mem_range]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨(inv (i.stalkMap x)).hom c, e.injective ?_⟩
      have hc' : (C.X.presheaf.stalkSpecializes (gen x)).hom c = e f := hc
      rw [← hc']
      refine (comm _).trans ?_
      congr 1
      exact CategoryTheory.IsIso.inv_hom_id_apply (i.stalkMap x) c
    · rintro ⟨s, rfl⟩
      exact ⟨(i.stalkMap x).hom s, (comm s).symm⟩
  · have hbot : ∀ a : O, a ∈ (t y).asIdeal → a = 0 := by
      intro a ha
      by_contra ha0
      let s := t.appTop.hom ((Scheme.ΓSpecIso (.of O)).inv.hom a)
      have hmem : ∀ z : 𝒳, z ∈ 𝒳.basicOpen s ↔ a ∉ (t z).asIdeal := by
        intro z
        rw [← Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine]
        rfl
      have hG : (t (genericPoint 𝒳)).asIdeal = ⊥ := by
        rw [← hg, ← Scheme.Hom.comp_apply, h.w, Scheme.Hom.comp_apply]
        exact w177126 O _
      have w690464 : IsUnit ((𝒳.presheaf.germ ⊤ (genericPoint 𝒳) (Opens.mem_top _)).hom s) := by
        rw [← Scheme.mem_basicOpen_top, hmem]
        intro haG
        rw [hG] at haG
        exact ha0 (Ideal.mem_bot.mp haG)
      have w003997 : ¬IsUnit ((𝒳.presheaf.germ ⊤ y (Opens.mem_top _)).hom s) := by
        rw [← Scheme.mem_basicOpen_top, hmem, not_not]
        exact ha
      obtain ⟨c, hc⟩ := (RingHom.mem_range).mp (hy a)
      have hcon : w285463.v996365 t a =
          (𝒳.presheaf.germ ⊤ (genericPoint 𝒳) (Opens.mem_top _)).hom s := rfl
      have hgy : algebraMap (𝒳.presheaf.stalk y) 𝒳.functionField
          ((𝒳.presheaf.germ ⊤ y (Opens.mem_top _)).hom s) =
          (𝒳.presheaf.germ ⊤ (genericPoint 𝒳) (Opens.mem_top _)).hom s := by
        change (𝒳.presheaf.germ ⊤ y (Opens.mem_top _) ≫
          𝒳.presheaf.stalkSpecializes (gen y)).hom s = _
        rw [TopCat.Presheaf.germ_stalkSpecializes]
      have hinj : Function.Injective (algebraMap (𝒳.presheaf.stalk y) 𝒳.functionField) :=
        IsFractionRing.injective _ _
      apply w003997
      refine IsUnit.of_mul_eq_one c (hinj ?_)
      rw [map_mul, map_one, hgy, hc, hcon]
      exact mul_inv_cancel₀ w690464.ne_zero
    have w167635 : t y = (spec O.subtype) (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum F) := by
      refine PrimeSpectrum.ext (Eq.trans ?_ (w177126 O _).symm)
      ext a
      exact ⟨fun ha => Ideal.mem_bot.mpr (hbot a ha),
        fun ha => (Ideal.mem_bot.mp ha) ▸ Ideal.zero_mem _⟩
    obtain ⟨p, hp, -⟩ := Scheme.exists_preimage_of_isPullback h y _ w167635
    exact ⟨p, hp⟩

end w620443

theorem w620443 : w287384 := by
  exact _root_.w439130.w893729.Scheme.w620443.v044035

end w439130.w893729.Scheme
