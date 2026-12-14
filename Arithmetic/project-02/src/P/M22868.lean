import P.M42263

noncomputable section

namespace w439130.w285463



namespace w425698
open CategoryTheory AlgebraicGeometry

theorem w062462 {R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X]
    (t : X ⟶ Spec (.of R)) :
    X.fromSpecStalk (genericPoint X) ≫ t = Spec.map (CommRingCat.ofHom (v996365 t)) := by
  apply ext_of_isAffine
  rw [v996365, CommRingCat.ofHom_hom, ← cancel_mono (Scheme.ΓSpecIso _).hom,
    Scheme.ΓSpecIso_naturality, Iso.hom_inv_id_assoc]
  change (t.appTop ≫ (X.fromSpecStalk _).appTop) ≫ _ = _
  rw [Scheme.fromSpecStalk_appTop]
  simp only [Category.assoc, homOfLE_refl, op_id, CategoryTheory.Functor.map_id,
    Iso.inv_hom_id, Category.comp_id]

theorem w265203 {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] (p : X ⟶ Y) [Flat p] :
    p (genericPoint X) = genericPoint Y := by
  obtain ⟨x, hx, hpx⟩ := Flat.generalizingMap p
    ((genericPoint_spec Y).specializes (Set.mem_univ (p (genericPoint X))))
  have : x = genericPoint X :=
    (hx.antisymm ((genericPoint_spec X).specializes (Set.mem_univ x))).eq
  rw [← hpx, this]

theorem flat {F E : Type} [Field F] [Field E] [Algebra F E] {C : w285463 F}
    {C' : w285463 E} {p : C'.X ⟶ C.X} (hp : v624124 p) : Flat p := by
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap F E))) := by
    rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
    infer_instance
  exact MorphismProperty.of_isPullback (P := @Flat) (IsPullback.flip hp) this

theorem w215235 {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] (p : X ⟶ Y)
    (h0 : p (genericPoint X) ⤳ genericPoint Y) (y : X) (a : Y.presheaf.stalk (p y)) :
    (Y.presheaf.stalkSpecializes h0 ≫ p.stalkMap (genericPoint X)).hom
      (algebraMap (Y.presheaf.stalk (p y)) Y.functionField a) =
    algebraMap (X.presheaf.stalk y) X.functionField ((p.stalkMap y).hom a) := by
  have hX : genericPoint X ⤳ y := (genericPoint_spec X).specializes trivial
  have hY : genericPoint Y ⤳ p y := (genericPoint_spec Y).specializes trivial
  change ((Y.presheaf.stalkSpecializes hY ≫ Y.presheaf.stalkSpecializes h0) ≫
    p.stalkMap _).hom a = (p.stalkMap y ≫ X.presheaf.stalkSpecializes hX).hom a
  rw [TopCat.Presheaf.stalkSpecializes_comp, ← Scheme.Hom.stalkSpecializes_stalkMap]

theorem w752348 {X : Scheme.{0}} {R : CommRingCat.{0}} [IsLocalRing R] {f g : Spec R ⟶ X}
    (h : f = g) (hf : Function.Surjective (Scheme.stalkClosedPointTo f).hom) :
    Function.Surjective (Scheme.stalkClosedPointTo g).hom := by
  subst h
  exact hf

theorem w940069 {L : Type} [Field L] {S : CommRingCat.{0}} [IsLocalRing S]
    (φ : CommRingCat.of L ⟶ S) (z) :
    ∃ w, φ.hom w = (Scheme.stalkClosedPointTo (Spec.map φ)).hom z := by
  have hU := isAffineOpen_top (Spec (CommRingCat.of L))
  let x : (⊤ : (Spec (CommRingCat.of L)).Opens) :=
    ⟨(Spec.map φ) (IsLocalRing.closedPoint S), trivial⟩
  let _ : Algebra Γ(Spec (CommRingCat.of L), ⊤)
      ((Spec (CommRingCat.of L)).presheaf.stalk ((Spec.map φ) (IsLocalRing.closedPoint S))) :=
    TopCat.Presheaf.algebra_section_stalk _ x
  have := hU.isLocalization_stalk x
  have hg : ∀ c, (Scheme.stalkClosedPointTo (Spec.map φ)).hom
      (algebraMap Γ(Spec (CommRingCat.of L), ⊤) _ c) =
      φ.hom ((Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom c) := fun c =>
    congr_arg (fun m => m.hom c) (Scheme.germ_stalkClosedPointTo_Spec φ)
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (hU.primeIdealOf x).asIdeal.primeCompl z
  have hs : (Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom s ≠ 0 := by
    intro h
    apply s.2
    have h2 := congr_arg (Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom h
    simp only [map_zero] at h2
    rw [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply] at h2
    rw [h2]
    exact Ideal.zero_mem _
  have hu : IsUnit (φ.hom ((Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom s)) :=
    (Ne.isUnit hs).map φ.hom
  refine ⟨(Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom a *
    ((Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom s)⁻¹, ?_⟩
  have e1 := congr_arg (Scheme.stalkClosedPointTo (Spec.map φ)).hom
    (IsLocalization.mk'_spec ((Spec (CommRingCat.of L)).presheaf.stalk
      ((Spec.map φ) (IsLocalRing.closedPoint S))) a s)
  rw [map_mul, hg, hg] at e1
  rw [← hu.mul_left_inj, e1, ← map_mul, mul_assoc, inv_mul_cancel₀ hs, mul_one]

theorem v044035 : w472705 := by
  intro F E _ _ _ _ C C' p hp
  have := flat hp
  have hp' : IsPullback p C'.hom C.hom (Spec.map (CommRingCat.ofHom (algebraMap F E))) := hp
  have h0 : p (genericPoint C'.X) ⤳ genericPoint C.X := by rw [w265203 p]
  obtain ⟨I, w414730⟩ : ∃ I : C.X.functionField ⟶ C'.X.functionField,
      I = C.X.presheaf.stalkSpecializes h0 ≫ p.stalkMap (genericPoint C'.X) := ⟨_, rfl⟩
  have hM : C'.X.fromSpecStalk (genericPoint C'.X) ≫ p =
      Spec.map I ≫ C.X.fromSpecStalk (genericPoint C.X) := by
    rw [w414730, Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.SpecMap_stalkMap_fromSpecStalk]
  have hconst : CommRingCat.ofHom (v996365 C.hom) ≫ I =
      CommRingCat.ofHom (algebraMap F E) ≫ CommRingCat.ofHom (v996365 C'.hom) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, ← w062462, ← w062462,
      ← Category.assoc, ← hM, Category.assoc, hp'.w, Category.assoc]
  refine ⟨I.hom, fun a => congr_arg (fun m => m.hom a) hconst, ?_, fun y f => ?_⟩
  · set L := IntermediateField.adjoin E (Set.range I.hom) with hL
    have hI : ∀ f, I.hom f ∈ L := fun f => IntermediateField.subset_adjoin E _ ⟨f, rfl⟩
    let i' : C.field →+* L := I.hom.codRestrict L hI
    let ι : L →+* C'.field := L.val.toRingHom
    let a : Spec (CommRingCat.of L) ⟶ C.X :=
      Spec.map (CommRingCat.ofHom i') ≫ C.X.fromSpecStalk (genericPoint C.X)
    let b : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of E) :=
      Spec.map (CommRingCat.ofHom (algebraMap E L))
    have hab : a ≫ C.hom = b ≫ Spec.map (CommRingCat.ofHom (algebraMap F E)) := by
      simp only [a, b, Category.assoc, w062462, ← Spec.map_comp]
      congr 1
      ext c
      exact congr_arg (fun m => m.hom c) hconst
    have heq : C'.X.fromSpecStalk (genericPoint C'.X) =
        Spec.map (CommRingCat.ofHom ι) ≫ hp'.lift a b hab := by
      apply hp'.hom_ext
      · rw [hM, Category.assoc, hp'.lift_fst]
        simp only [a, ← Category.assoc, ← Spec.map_comp]
        congr 2
      · rw [w062462, Category.assoc, hp'.lift_snd]
        simp only [b, ← Spec.map_comp]
        congr 1
    have hs0 : Function.Surjective
        (Scheme.stalkClosedPointTo (C'.X.fromSpecStalk (genericPoint C'.X))).hom := by
      rw [Scheme.stalkClosedPointTo_fromSpecStalk]
      exact (TopCat.Presheaf.stalkCongr _ _).commRingCatIsoToRingEquiv.surjective
    have hs1 := w752348 heq hs0
    rw [Scheme.stalkClosedPointTo_comp] at hs1
    rw [eq_top_iff]
    intro w _
    obtain ⟨z, hz⟩ := hs1 w
    obtain ⟨v, w573381⟩ := w940069 (CommRingCat.ofHom ι)
      (((hp'.lift a b hab).stalkMap _).hom z)
    have hw : w = ι v := by
      rw [← hz]
      exact w573381.symm
    rw [hw]
    exact v.2
  · have hy := w215235 p h0 y
    rw [← w414730] at hy
    let φ := (p.stalkMap y).hom
    let _ : Algebra (C.X.presheaf.stalk (p y)) (C'.X.presheaf.stalk y) := φ.toAlgebra
    have : Module.Flat (C.X.presheaf.stalk (p y)) (C'.X.presheaf.stalk y) := Flat.stalkMap p y
    have : IsLocalHom (algebraMap (C.X.presheaf.stalk (p y)) (C'.X.presheaf.stalk y)) :=
      inferInstanceAs (IsLocalHom φ)
    have : Module.FaithfullyFlat (C.X.presheaf.stalk (p y)) (C'.X.presheaf.stalk y) :=
      Module.FaithfullyFlat.of_flat_of_isLocalHom
    have hloc : I.hom f ∈ w461946 y →
        ∃ d, algebraMap (C.X.presheaf.stalk (p y)) C.X.functionField d = f := by
      intro hf
      obtain ⟨c, hc⟩ := RingHom.mem_range.mp hf
      obtain ⟨a, b, hb, rfl⟩ :=
        IsFractionRing.div_surjective (A := C.X.presheaf.stalk (p y)) f
      have hb' : algebraMap (C.X.presheaf.stalk (p y)) C.X.functionField b ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
      have key : φ a = c * φ b := by
        apply IsFractionRing.injective (C'.X.presheaf.stalk y) C'.X.functionField
        rw [map_mul, hc, ← hy a, ← hy b, ← map_mul, div_mul_cancel₀ _ hb']
      have hab : a ∈ Ideal.span {b} := by
        rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := C'.X.presheaf.stalk y)
          (Ideal.span {b}), Ideal.mem_comap, Ideal.map_span, Set.image_singleton,
          Ideal.mem_span_singleton']
        exact ⟨c, key.symm⟩
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hab
      exact ⟨d, by rw [← hd, map_mul, mul_div_assoc, div_self hb', mul_one]⟩
    refine ⟨⟨fun hf => RingHom.mem_range.mpr (hloc hf), fun hf => ?_⟩, ⟨?_, ?_⟩⟩
    · obtain ⟨a, rfl⟩ := RingHom.mem_range.mp hf
      exact RingHom.mem_range.mpr ⟨φ a, (hy a).symm⟩
    · rintro ⟨c, hc, hcf⟩
      obtain ⟨d, rfl⟩ := hloc (RingHom.mem_range.mpr ⟨c, hcf⟩)
      refine ⟨d, ?_, rfl⟩
      have hdc : φ d = c := IsFractionRing.injective (C'.X.presheaf.stalk y) C'.X.functionField
        (by rw [← hy d, hcf])
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hc ⊢
      exact fun hu => hc (hdc ▸ hu.map φ)
    · rintro ⟨a, ha, rfl⟩
      refine ⟨φ a, ?_, (hy a).symm⟩
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
      exact fun hu => ha (isUnit_of_map_unit φ a hu)

end w425698

theorem w425698 : w187568 := by
  exact fun _ => w425698.v044035

end w439130.w285463
