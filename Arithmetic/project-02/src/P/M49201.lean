import P.M14448

noncomputable section
namespace w439130.w893729.w052580
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential w285463 TopologicalSpace
open scoped TensorProduct

namespace w154988

theorem w177126 {A E : Type} [CommRing A] [Field E] [Algebra A E] [IsFractionRing A E] (q : Spec (.of E)) :
    ((spec (algebraMap A E)) q).asIdeal = ⊥ := by
  have hq : (q : PrimeSpectrum E).asIdeal = ⊥ :=
    @Ideal.eq_bot_of_prime _ _ _ (q : PrimeSpectrum E).isPrime
  change Ideal.comap (algebraMap A E) (q : PrimeSpectrum E).asIdeal = ⊥
  rw [hq]
  exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective A E)

theorem gen {X : Scheme.{0}} [IrreducibleSpace X] (x : X) : genericPoint X ⤳ x :=
  (genericPoint_spec X).specializes trivial

end w154988

open w154988 in
theorem w154988 : w985652 := by
  intro _ E A _ _ _ _ _ _ C _ _ 𝒳 f i hM
  have h := hM.fibre
  have := hM.flat
  have := hM.reduced
  have hrange : ∀ y, y ∈ Set.range i ↔ (f y).asIdeal = ⊥ := by
    intro y
    constructor
    · rintro ⟨x, rfl⟩
      rw [← Scheme.Hom.comp_apply, h.w, Scheme.Hom.comp_apply]
      exact w177126 _
    · intro hy
      have w167635 : f y = (spec (algebraMap A E)) (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum E) :=
        PrimeSpectrum.ext (hy.trans (w177126 _).symm)
      obtain ⟨p, hp, -⟩ := Scheme.exists_preimage_of_isPullback h y _ w167635
      exact ⟨p, hp⟩
  have hspec : ∀ y, i (genericPoint C.X) ⤳ y := by
    intro y
    have h0 : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) ⤳ f y :=
      (PrimeSpectrum.le_iff_specializes _ _).mp bot_le
    obtain ⟨y', hy', hf⟩ := Flat.generalizingMap f h0
    obtain ⟨x, rfl⟩ := (hrange y').mpr (by rw [hf])
    exact ((gen x).map i.continuous).trans hy'
  have hgp : IsGenericPoint (i (genericPoint C.X)) (Set.univ : Set 𝒳) :=
    isGenericPoint_iff_specializes.mpr fun y => ⟨fun _ => trivial, fun _ => hspec y⟩
  have : IrreducibleSpace 𝒳 := by
    have hirr := hgp.isIrreducible
    exact { isPreirreducible_univ := hirr.2, toNonempty := ⟨i (genericPoint C.X)⟩ }
  have : IsReduced 𝒳 := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian f
  have hint : IsIntegral 𝒳 := isIntegral_of_irreducibleSpace_of_isReduced 𝒳
  have hi : IsPreimmersion i :=
    MorphismProperty.of_isPullback (P := @IsPreimmersion) h.flip
      (IsPreimmersion.of_isLocalization (nonZeroDivisors A))
  have hsurj : ∀ x, Function.Surjective (i.stalkMap x) := fun x => i.stalkMap_surjective x
  have hg : i (genericPoint C.X) = genericPoint 𝒳 := hgp.eq (genericPoint_spec 𝒳)
  have h1 : i (genericPoint C.X) ⤳ genericPoint 𝒳 := (Inseparable.of_eq hg).specializes
  have h2 : genericPoint 𝒳 ⤳ i (genericPoint C.X) := (Inseparable.of_eq hg).specializes'
  let φ : 𝒳.presheaf.stalk (genericPoint 𝒳) ⟶ C.X.presheaf.stalk (genericPoint C.X) :=
    𝒳.presheaf.stalkSpecializes h1 ≫ i.stalkMap (genericPoint C.X)
  let φ' : 𝒳.functionField →+* C.field := φ.hom
  have hφ : Function.Bijective φ' := by
    refine ⟨φ'.injective, fun c => ?_⟩
    obtain ⟨s, rfl⟩ := hsurj _ c
    refine ⟨(𝒳.presheaf.stalkSpecializes h2).hom s, ?_⟩
    change (𝒳.presheaf.stalkSpecializes h2 ≫ φ).hom s = _
    simp [φ]
  let e : 𝒳.functionField ≃+* C.field := RingEquiv.ofBijective φ' hφ
  refine ⟨hint, e, hg, fun a => ?_, fun U g hU a => ?_, fun x u => ?_, hrange⟩
  · have key : (Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop ≫
        𝒳.presheaf.germ ⊤ (genericPoint 𝒳) (Opens.mem_top _) ≫ φ =
        CommRingCat.ofHom (algebraMap A E) ≫ (Scheme.ΓSpecIso (.of E)).inv ≫ C.hom.appTop ≫
          C.X.presheaf.germ ⊤ (genericPoint C.X) (Opens.mem_top _) := by
      simp only [φ]
      rw [TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap]
      change _ ≫ f.appTop ≫ i.appTop ≫ C.X.presheaf.germ ⊤ _ (Opens.mem_top _) = _
      rw [← Scheme.Hom.comp_appTop_assoc, h.w, Scheme.Hom.comp_appTop_assoc,
        ← Scheme.ΓSpecIso_inv_naturality_assoc]
    rw [IsScalarTower.algebraMap_apply A E C.field]
    exact ConcreteCategory.congr_hom key a
  · have key : 𝒳.presheaf.germ U _ g ≫ φ = i.app U ≫ C.X.presheaf.germ _ _ hU := by
      simp only [φ]
      rw [TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap]
    exact ConcreteCategory.congr_hom key a
  · have w362322 : 𝒳.presheaf.stalkSpecializes (gen (i x)) ≫ φ =
        i.stalkMap x ≫ C.X.presheaf.stalkSpecializes (gen x) := by
      simp only [φ]
      rw [← Category.assoc, TopCat.Presheaf.stalkSpecializes_comp,
        Scheme.Hom.stalkSpecializes_stalkMap i _ _ (gen x)]
    have comm : ∀ s, e ((𝒳.presheaf.stalkSpecializes (gen (i x))).hom s) =
        (C.X.presheaf.stalkSpecializes (gen x)).hom ((i.stalkMap x).hom s) :=
      fun s => ConcreteCategory.congr_hom w362322 s
    simp only [w285463.w461946, RingHom.mem_range]
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨s, rfl⟩ := hsurj x c
      exact ⟨s, e.injective ((comm s).trans hc)⟩
    · rintro ⟨s, rfl⟩
      exact ⟨(i.stalkMap x).hom s, (comm s).symm⟩

end w439130.w893729.w052580
