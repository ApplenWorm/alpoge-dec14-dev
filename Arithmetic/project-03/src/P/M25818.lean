module
public import P.M40813

@[expose] public section

noncomputable section

namespace w439130.w611278.w681870

open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace w142945

theorem w776084 {L L' B E E' : Type} [Field L] [Field L'] [CommRing B] [IsDomain B]
    [Algebra L B] [Field E] [Algebra L E] [Algebra B E] [IsFractionRing B E] [Algebra L L'] [Field E']
    (hE : ∀ l : L, algebraMap L E l = algebraMap B E (algebraMap L B l))
    (θ : L' ⊗[L] B →+* E') (hθ : Function.Injective θ) (hgen : Subfield.closure (Set.range θ) = ⊤) :
    ∃ ψ : E →+* E', w765773 (algebraMap L L') (algebraMap L E)
      (θ.comp Algebra.TensorProduct.includeLeftRingHom) ψ := by
  have hinj : Function.Injective (θ.comp (Algebra.TensorProduct.includeRight (R := L) (A := L')
      (B := B)).toRingHom) :=
    hθ.comp (Algebra.TensorProduct.includeRight_injective (algebraMap L L').injective)
  let ψ : E →+* E' := IsFractionRing.lift hinj
  have hψ (b : B) : ψ (algebraMap B E b) = θ (1 ⊗ₜ b) := IsFractionRing.lift_algebraMap hinj b
  have hmul (l : L') (b : B) : θ (l ⊗ₜ b) = θ (l ⊗ₜ 1) * ψ (algebraMap B E b) := by
    rw [hψ, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  refine ⟨ψ, ?_, ?_, ?_⟩
  · ext l
    simp only [RingHom.comp_apply, hE, hψ]
    change θ (1 ⊗ₜ algebraMap L B l) = θ (algebraMap L L' l ⊗ₜ 1)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one (A := L'), TensorProduct.smul_tmul]
  · have e : (algebraMap L E).toAlgebra = ‹Algebra L E› := Algebra.algebra_ext _ _ fun _ => rfl
    letI : Algebra L' E' := (θ.comp Algebra.TensorProduct.includeLeftRingHom).toAlgebra
    intro n x hx₀
    have hx : LinearIndependent L x := by rw [← e]; exact hx₀
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors B) x
    choose y hy using hd
    have w579870 : algebraMap B E d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
    let β : B →ₗ[L] E :=
      { toFun := algebraMap B E
        map_add' := map_add _
        map_smul' := fun l b => by
          rw [Algebra.smul_def, map_mul, ← hE, RingHom.id_apply, Algebra.smul_def] }
    have hyx : β ∘ y = fun i => algebraMap B E d * x i := funext fun i => (hy i).trans (Algebra.smul_def _ _)
    have hyi : LinearIndependent L y := by
      refine LinearIndependent.of_comp β ?_
      rw [hyx]
      exact hx.map' (LinearMap.mulLeft L (algebraMap B E d))
        (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ w579870))
    have h1 : LinearIndependent L' ((1 : L') ⊗ₜ[L] y ·) := Module.Flat.linearIndependent_one_tmul hyi
    let w840279 : L' ⊗[L] B →ₐ[L'] E' := { θ with commutes' := fun _ => rfl }
    have h2 := h1.map' w840279.toLinearMap (LinearMap.ker_eq_bot.mpr hθ)
    have hu : ψ (algebraMap B E d) ≠ 0 := (map_ne_zero ψ).mpr w579870
    have h3 := h2.map' (LinearMap.mulLeft L' (ψ (algebraMap B E d))⁻¹)
      (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ (inv_ne_zero hu)))
    convert h3 using 1
    funext i
    change ψ (x i) = (ψ (algebraMap B E d))⁻¹ * θ (1 ⊗ₜ y i)
    rw [← hψ, hy i, Algebra.smul_def, map_mul, inv_mul_cancel_left₀ hu]
  · rw [eq_top_iff, ← hgen, Subfield.closure_le]
    rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul l b =>
      rw [hmul]
      exact mul_mem (Subfield.subset_closure (Or.inl ⟨l, rfl⟩))
        (Subfield.subset_closure (Or.inr ⟨_, rfl⟩))
    | add s t hs ht => rw [map_add]; exact add_mem hs ht

def v288993 {L L' : Type} [Field L] [Field L'] (a : L →+* L') (A : w864268 L) : w864268 L' where
  toOver := (Over.pullback (Spec.map (CommRingCat.ofHom a))).obj A.toOver
  grp := Functor.grpObjObj (F := Over.pullback (Spec.map (CommRingCat.ofHom a))) (G := A.toOver)
  proper := inferInstanceAs (IsProper (pullback.snd A.toOver.hom (Spec.map (CommRingCat.ofHom a))))
  integral := inferInstanceAs (GeometricallyIntegral (pullback.snd A.toOver.hom (Spec.map (CommRingCat.ofHom a))))

private theorem w098342 {F : Type} [Field F] {X : Scheme} (f : X ⟶ Spec (.of F)) [IsIntegral X]
    [Nonempty (⊤ : X.Opens)] (V : X.Opens) [Nonempty V] (c : Γ(Spec (.of F), ⊤)) :
    X.germToFunctionField V (f.appLE ⊤ V (by simp) c) = X.germToFunctionField ⊤ (f.appTop c) := by
  simp only [Scheme.germToFunctionField, Scheme.Hom.appLE, CommRingCat.comp_apply,
    TopCat.Presheaf.germ_res_apply]
  rfl

end w142945

open w142945 in
public theorem w223029 : w142945 := by
  intro L L' _ _ _ _ a A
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
  exact ⟨v288993 a A, ψ, hc ▸ hψ⟩

end w439130.w611278.w681870
