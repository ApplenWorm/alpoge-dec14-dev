import P.M17601
import P.M25818

noncomputable section

namespace w439130.w611278.Dual

open CategoryTheory Limits AlgebraicGeometry TensorProduct NumberField w681870 w681870.w142945

namespace w155026

theorem w098342 {F : Type} [Field F] {X : Scheme} (f : X ⟶ Spec (.of F)) [IsIntegral X]
    [Nonempty (⊤ : X.Opens)] (V : X.Opens) [Nonempty V] (c : Γ(Spec (.of F), ⊤)) :
    X.germToFunctionField V (f.appLE ⊤ V (by simp) c) = X.germToFunctionField ⊤ (f.appTop c) := by
  simp only [Scheme.germToFunctionField, Scheme.Hom.appLE, CommRingCat.comp_apply,
    TopCat.Presheaf.germ_res_apply]
  rfl


theorem w577104 {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
    (a : L →+* L') (A : w864268 L) :
    ∃ ψ : A.v777681 →+* (v288993 a A).v777681,
      w765773 a (algebraMap L _) (algebraMap L' _) ψ := by
  letI : Algebra L L' := a.toAlgebra
  set X := A.toOver.left
  set f : X ⟶ Spec (.of L) := A.toOver.hom
  let y : Spec (.of L') ⟶ Spec (.of L) := Spec.map (CommRingCat.ofHom (algebraMap L L'))
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (genericPoint X)) isOpen_univ
  replace hV : IsAffineOpen V := hV
  have : Nonempty V := ⟨⟨_, hxV⟩⟩
  let φ : CommRingCat.of L ⟶ Γ(X, V) := (Scheme.ΓSpecIso (.of L)).inv ≫ f.appLE ⊤ V (by simp)
  have hsq : hV.fromSpec ≫ f = Spec.map φ := by
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hV (by simp),
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  letI : Algebra L Γ(X, V) := φ.hom.toAlgebra
  have hE (c : L) : algebraMap L A.v777681 c =
      algebraMap Γ(X, V) A.v777681 (algebraMap L Γ(X, V) c) := (w098342 f V _).symm
  have := functionField_isFractionRing_of_isAffineOpen X V hV
  have w512847 : IsIntegral (pullback f y) :=
    pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := f)) _ y
  have hout := (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct L Γ(X, V) L')).flip
  have hφ : CommRingCat.ofHom (algebraMap L Γ(X, V)) = φ := rfl
  let k : Spec (.of (Γ(X, V) ⊗[L] L')) ⟶ pullback f y :=
    pullback.lift
      (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ hV.fromSpec)
      (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom))
      (by rw [Category.assoc, hsq, ← hφ]; exact hout.w.symm)
  have hleft : IsPullback k (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom))
      (pullback.fst f y) hV.fromSpec := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback f y).flip
    rw [pullback.lift_snd, hsq, ← hφ]
    exact hout
  have : IsOpenImmersion k :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hleft.flip inferInstance
  have : IsIntegral (Spec (.of (Γ(X, V) ⊗[L] L'))) := isIntegral_of_isOpenImmersion k
  have : IsDomain (Γ(X, V) ⊗[L] L') := (affine_isIntegral_iff _).mp this
  have hk : k ≫ pullback.snd f y =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) := pullback.lift_snd _ _ _
  have hgen : k (genericPoint (Spec (CommRingCat.of (Γ(X, V) ⊗[L] L')))) =
      genericPoint (pullback f y : Scheme) :=
    genericPoint_eq_of_isOpenImmersion k
  let e : (pullback f y).functionField ≅ (Spec (CommRingCat.of (Γ(X, V) ⊗[L] L'))).functionField :=
    (pullback f y).presheaf.stalkCongr (.of_eq hgen.symm) ≪≫
      asIso (k.stalkMap (genericPoint (Spec (CommRingCat.of (Γ(X, V) ⊗[L] L')))))
  have : IsDomain (CommRingCat.of (Γ(X, V) ⊗[L] L')) := inferInstance
  letI : Algebra (CommRingCat.of (Γ(X, V) ⊗[L] L')) (Spec (CommRingCat.of (Γ(X, V) ⊗[L] L'))).functionField :=
    instAlgebraCarrierFunctionFieldSpec _
  have : IsFractionRing (CommRingCat.of (Γ(X, V) ⊗[L] L'))
      (Spec (CommRingCat.of (Γ(X, V) ⊗[L] L'))).functionField :=
    functionField_isFractionRing_of_affine _
  let w316332 : (v288993 a A).v777681 ≃+* (Spec (CommRingCat.of (Γ(X, V) ⊗[L] L'))).functionField :=
    e.commRingCatIsoToRingEquiv
  let w930615 : (CommRingCat.of (Γ(X, V) ⊗[L] L')) →+* (v288993 a A).v777681 :=
    w316332.symm.toRingHom.comp
      (algebraMap (CommRingCat.of (Γ(X, V) ⊗[L] L')) (Spec (CommRingCat.of (Γ(X, V) ⊗[L] L'))).functionField)
  have hθ₀ : Function.Injective w930615 :=
    w316332.symm.injective.comp (IsFractionRing.injective (CommRingCat.of (Γ(X, V) ⊗[L] L')) _)
  have w684268 : Subfield.closure (Set.range w930615) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨p, q, -, hpq⟩ := IsFractionRing.div_surjective (A := (CommRingCat.of (Γ(X, V) ⊗[L] L')))
      (w316332 z)
    have hz : z = w930615 p / w930615 q := by
      apply w316332.injective
      simp [w930615, map_div₀, hpq]
    rw [hz]
    exact div_mem (Subfield.subset_closure ⟨p, rfl⟩) (Subfield.subset_closure ⟨q, rfl⟩)
  have w982975 (c : L') : w930615 (1 ⊗ₜ c) = algebraMap L' (v288993 a A).v777681 c := by
    change w316332.symm _ = _
    rw [RingEquiv.symm_apply_eq]
    have hAlg : algebraMap L' (v288993 a A).v777681 c = (pullback f y).presheaf.germ ⊤
        (genericPoint (pullback f y : Scheme)) trivial
        ((pullback.snd f y).appTop ((Scheme.ΓSpecIso (.of L')).inv c)) := rfl
    change _ = e.hom (algebraMap L' (v288993 a A).v777681 c)
    rw [hAlg]
    change _ = k.stalkMap (genericPoint _)
      ((pullback f y).presheaf.stalkSpecializes (Inseparable.of_eq hgen.symm).ge _)
    erw [TopCat.Presheaf.germ_stalkSpecializes_apply, Scheme.Hom.germ_stalkMap_apply]
    have h1 : k.app ⊤ ((pullback.snd f y).appTop ((Scheme.ΓSpecIso (.of L')).inv c)) =
        (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom)).appTop
          ((Scheme.ΓSpecIso (.of L')).inv c) := by
      rw [← hk]
      rfl
    have h2 : (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom)).appTop
        ((Scheme.ΓSpecIso (.of L')).inv c) = (Scheme.ΓSpecIso (.of (Γ(X, V) ⊗[L] L'))).inv (1 ⊗ₜ c) :=
      (congrArg (fun φ => φ.hom c) (Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := L) (A := Γ(X, V)) (B := L')).toRingHom))).symm
    rw [h1]
    erw [h2]
    rfl
  let θ : L' ⊗[L] Γ(X, V) →+* (v288993 a A).v777681 :=
    w930615.comp (Algebra.TensorProduct.comm L L' Γ(X, V)).toRingEquiv.toRingHom
  have hθ : Function.Injective θ := hθ₀.comp (Algebra.TensorProduct.comm L L' _).injective
  have w411643 : Subfield.closure (Set.range θ) = ⊤ := by
    rw [← w684268]
    congr 1
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨(Algebra.TensorProduct.comm L L' _).symm t, by simp [θ]⟩
  obtain ⟨ψ, hψ⟩ := w776084 hE θ hθ w411643
  have hc : θ.comp Algebra.TensorProduct.includeLeftRingHom = algebraMap L' (v288993 a A).v777681 := by
    ext c
    exact w982975 c
  exact ⟨ψ, hc ▸ hψ⟩

def w985196 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (a : K →+* L)
    {A : w864268 K} (𝒩 : w611878 A (𝓞 K)) : w611878 (v288993 a A) (𝓞 L) := by
  haveI := 𝒩.smooth
  haveI := 𝒩.separated
  haveI := 𝒩.w004176
  let z : Spec (.of (𝓞 L)) ⟶ Spec (.of (𝓞 K)) := Spec.map (CommRingCat.ofHom (RingOfIntegers.mapRingHom a))
  let y : Spec (.of L) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom a)
  have hyz : y ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) =
      Spec.map (CommRingCat.ofHom (algebraMap (𝓞 L) L)) ≫ z := by
    simp only [y, z, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
  have w641148 : IsPullback (pullback.fst A.toOver.hom y ≫ 𝒩.w630204) (pullback.snd A.toOver.hom y) 𝒩.hom
      (y ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))) :=
    (IsPullback.of_hasPullback A.toOver.hom y).paste_horiz 𝒩.isPullback
  have hw : (pullback.fst A.toOver.hom y ≫ 𝒩.w630204) ≫ 𝒩.hom =
      (pullback.snd A.toOver.hom y ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 L) L))) ≫ z := by
    simpa only [Category.assoc, hyz] using w641148.w
  exact
    { left := pullback 𝒩.hom z
      hom := pullback.snd 𝒩.hom z
      smooth := inferInstance
      separated := inferInstance
      w004176 := inferInstance
      w630204 := pullback.lift (pullback.fst A.toOver.hom y ≫ 𝒩.w630204)
        (pullback.snd A.toOver.hom y ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 L) L)))
        hw
      isPullback := by
        refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback 𝒩.hom z)
        convert w641148 using 1 <;>
          first
          | exact pullback.lift_fst _ _ hw
          | exact heq_of_eq (pullback.lift_fst _ _ hw)
          | exact hyz.symm
          | exact heq_of_eq hyz.symm
          | rfl
          | exact HEq.rfl }

theorem w093027 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (a : K →+* L) {A : w864268 K} (𝒩 : w611878 A (𝓞 K)) [IsProper 𝒩.hom] :
    IsProper (w985196 a 𝒩).hom :=
  inferInstanceAs (IsProper (pullback.snd 𝒩.hom _))

end w155026

open w155026 in
theorem w290964 : w155026 := by
  intro K L _ _ _ _ a A ⟨𝒩, w610743⟩
  obtain ⟨ψ, hψ⟩ := w577104 a A
  exact ⟨v288993 a A, ψ, hψ, w985196 a 𝒩, w093027 a 𝒩⟩

end w439130.w611278.Dual
