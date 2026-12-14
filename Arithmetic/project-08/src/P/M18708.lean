import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w643677

open CategoryTheory AlgebraicGeometry

lemma w976286 {R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X]
    (t : X ⟶ Spec (.of R)) :
    X.fromSpecStalk (genericPoint X) ≫ t = Spec.map (CommRingCat.ofHom (v996365 t)) := by
  have h1 : t = t ≫ (Spec (.of R)).toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso (.of R)).inv := by
    rw [← SpecMap_ΓSpecIso_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id,
      Category.comp_id]
  conv_lhs => rw [h1]
  rw [Scheme.toSpecΓ_naturality_assoc, Scheme.fromSpecStalk_toSpecΓ_assoc,
    ← Spec.map_comp, ← Spec.map_comp, v996365, CommRingCat.ofHom_hom, Category.assoc]

def v779970 {F : Type} [Field F] (C C' : w285463 F) (e : C'.field →ₐ[F] C.field) :
    Spec C.X.functionField ⟶ C'.X :=
  Spec.map (CommRingCat.ofHom e.toRingHom) ≫ C'.X.fromSpecStalk (genericPoint C'.X)

lemma w295701 {F : Type} [Field F] (C C' : w285463 F) (e : C'.field →ₐ[F] C.field) :
    v779970 C C' e ≫ C'.hom = C.X.fromSpecStalk (genericPoint C.X) ≫ C.hom := by
  rw [v779970, Category.assoc, w976286, w976286]
  refine (Spec.map_comp _ _).symm.trans ?_
  congr 1
  ext a
  exact e.commutes a

lemma v829727 (hL : w093951) {F : Type} [Field F] (C : w285463 F) (x : C.X) :
    ValuationRing (C.X.presheaf.stalk x) := by
  obtain ⟨-, E, hE⟩ := hL F C
  rw [ValuationRing.iff_isInteger_or_isInteger (C.X.presheaf.stalk x) C.X.functionField]
  intro y
  have h : (E x).1.toSubring = w461946 x := (hE x).1
  have key : ∀ z, z ∈ (E x).1 → IsLocalization.IsInteger (C.X.presheaf.stalk x) z := by
    intro z hz
    have hz' : z ∈ w461946 x := h ▸ hz
    obtain ⟨w, hw⟩ := hz'
    exact ⟨w, hw⟩
  rcases (E x).1.mem_or_inv_mem y with h' | h'
  · exact Or.inl (key y h')
  · exact Or.inr (key _ h')

lemma w352074 {X : Scheme.{0}} [IsIntegral X] (U : X.Opens) {x : X}
    (hx : x ∈ U) (hη : genericPoint X ∈ U) :
    U.fromSpecStalkOfMem (genericPoint X) hη =
      Spec.map (X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial)) ≫
        U.fromSpecStalkOfMem x hx := by
  rw [← cancel_mono U.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
    Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

instance w354250 (X : Scheme.{0}) [IsIntegral X] :
    IsDominant (X.fromSpecStalk (genericPoint X)) := by
  refine ⟨Dense.mono (s₁ := {genericPoint X}) ?_ ?_⟩
  · rintro _ rfl
    exact ⟨_, Scheme.fromSpecStalk_closedPoint⟩
  · rw [dense_iff_closure_eq]
    exact (genericPoint_spec X).def

def v940944 (hL : w093951) {F : Type} [Field F] (C C' : w285463 F)
    (e : C'.field →ₐ[F] C.field) (x : C.X) : ValuativeCommSq C'.hom :=
  haveI hd : IsDomain (C.X.presheaf.stalk x) := inferInstance
  @ValuativeCommSq.mk _ _ C'.hom (C.X.presheaf.stalk x) _ hd (v829727 hL C x)
    C.X.functionField _ _ _ (v779970 C C' e) (C.X.fromSpecStalk x ≫ C.hom) ⟨by
      rw [w295701]
      exact (Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc
        ((genericPoint_spec C.X).specializes trivial) C.hom).symm⟩

lemma lift (hL : w093951) {F : Type} [Field F] (C C' : w285463 F)
    (e : C'.field →ₐ[F] C.field) (x : C.X) :
    ∃ l : Spec (C.X.presheaf.stalk x) ⟶ C'.X,
      Spec.map (C.X.presheaf.stalkSpecializes ((genericPoint_spec C.X).specializes trivial)) ≫
        l = v779970 C C' e ∧ l ≫ C'.hom = C.X.fromSpecStalk x ≫ C.hom := by
  have hU : UniversallyClosed C'.hom := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at hU
  obtain ⟨⟨l, w239942, w667311⟩⟩ := (hU.1 (v940944 hL C C' e x)).exists_lift
  exact ⟨l, w239942, w667311⟩

end w643677

open CategoryTheory AlgebraicGeometry w643677 in
theorem w643677 : w623913 := by
  intro hL F _ C C' e
  have : C'.X.IsSeparated := ⟨by
    rw [← Limits.terminal.comp_from C'.hom]
    infer_instance⟩
  have hg := w295701 C C' e
  let φ := Scheme.RationalMap.ofFunctionField C.hom C'.hom (v779970 C C' e) hg
  have hφ : φ.fromFunctionField = v779970 C C' e :=
    Scheme.RationalMap.fromFunctionField_ofFunctionField _ _ _ _
  have hdom : φ.domain = ⊤ := by
    refine top_unique fun x _ => ?_
    obtain ⟨l, w239942, w667311⟩ := lift hL C C' e x
    let P := Scheme.PartialMap.ofFromSpecStalk C.hom C'.hom l w667311
    have hx : x ∈ P.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk _ _ _ _
    refine Scheme.RationalMap.mem_domain.mpr ⟨P, hx, ?_⟩
    refine Scheme.RationalMap.eq_of_fromFunctionField_eq _ _ ?_
    rw [hφ, Scheme.RationalMap.fromFunctionField_toRationalMap]
    have hl := Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk C.hom C'.hom l w667311
    dsimp only [Scheme.PartialMap.fromFunctionField, Scheme.PartialMap.fromSpecStalkOfMem] at hl ⊢
    rw [w352074 _ hx, Category.assoc, hl]
    exact w239942
  let Q := φ.toPartialMap
  have hQ : Q.domain = ⊤ := hdom
  have : IsIso Q.domain.ι := by
    rw [← C.X.isoOfEq_hom_ι hQ]
    have : IsIso (⊤ : C.X.Opens).ι := show IsIso C.X.topIso.hom from inferInstance
    infer_instance
  have hgen : C.X.fromSpecStalk (genericPoint C.X) ≫ inv Q.domain.ι ≫ Q.hom =
      v779970 C C' e := by
    have hη : genericPoint C.X ∈ Q.domain := hQ ▸ trivial
    rw [← Q.domain.fromSpecStalkOfMem_ι _ hη, Category.assoc, IsIso.hom_inv_id_assoc, ← hφ,
      ← φ.toRationalMap_toPartialMap, Scheme.RationalMap.fromFunctionField_toRationalMap]
    rfl
  refine ⟨inv Q.domain.ι ≫ Q.hom, ?_, hgen⟩
  refine ext_of_isDominant (C.X.fromSpecStalk (genericPoint C.X)) ?_
  rw [← Category.assoc, hgen, hg]

end w439130.w285463
