module
public import P.M12422

noncomputable section

namespace w439130.w611278

open CategoryTheory Limits AlgebraicGeometry TensorProduct IntermediateField

private theorem w914262 (F F' : Type) [Field F] [Field F'] [Algebra F F']
    [FiniteDimensional F F'] [IsDomain (F' ⊗[F] F')] : Module.finrank F F' = 1 := by
  have hint : Algebra.IsIntegral F' (F' ⊗[F] F') := Algebra.IsIntegral.of_finite F' _
  have hinj : Function.Injective (algebraMap F' (F' ⊗[F] F')) := (algebraMap F' _).injective
  have w291879 : IsField (F' ⊗[F] F') :=
    (Algebra.IsIntegral.isField_iff_isField hinj).mp (Field.toIsField F')
  have hμ : Function.Injective (Algebra.TensorProduct.lmul'' (S := F') F) := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    by_contra h
    obtain ⟨u, hu⟩ := w291879.mul_inv_cancel h
    have := congrArg (Algebra.TensorProduct.lmul'' (S := F') F) hu
    rw [map_mul, ht, zero_mul, map_one] at this
    exact zero_ne_one this
  have hle := LinearMap.finrank_le_finrank_of_injective
    (f := (Algebra.TensorProduct.lmul'' (S := F') F).toLinearMap) hμ
  rw [Module.finrank_baseChange, Module.finrank_self] at hle
  have hpos : 0 < Module.finrank F F' := Module.finrank_pos
  omega


private theorem w098342 {F : Type} [Field F] {X : Scheme} (f : X ⟶ Spec (.of F)) [IsIntegral X]
    [Nonempty (⊤ : X.Opens)] (V : X.Opens) [Nonempty V] (c : Γ(Spec (.of F), ⊤)) :
    X.germToFunctionField V (f.appLE ⊤ V (by simp) c) = X.germToFunctionField ⊤ (f.appTop c) := by
  simp only [Scheme.germToFunctionField, Scheme.Hom.appLE, CommRingCat.comp_apply,
    TopCat.Presheaf.germ_res_apply]
  rfl

public theorem w221130 : w161109 := by
  intro F _ A x hx
  set X := A.toOver.left
  set f : X ⟶ Spec (.of F) := A.toOver.hom
  obtain ⟨U, hU, s, hs⟩ := X.presheaf.exists_germ_eq (x := genericPoint X) x
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hU U.2
  replace hV : IsAffineOpen V := hV
  have : Nonempty V := ⟨⟨_, hxV⟩⟩
  have hVU' : V ≤ U := hVU
  set t : Γ(X, V) := X.presheaf.map (homOfLE hVU').op s with w709570
  have hxt : X.germToFunctionField V t = x := by
    simp only [w709570, Scheme.germToFunctionField]
    rw [TopCat.Presheaf.germ_res_apply]
    exact hs
  let φ : CommRingCat.of F ⟶ Γ(X, V) := (Scheme.ΓSpecIso (.of F)).inv ≫ f.appLE ⊤ V (by simp)
  have hsq : hV.fromSpec ≫ f = Spec.map φ := by
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hV (by simp),
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  let _ : Algebra F Γ(X, V) := φ.hom.toAlgebra
  have hγ : ∀ c : F, X.germToFunctionField V (algebraMap F Γ(X, V) c) =
      algebraMap F A.v777681 c := fun c ↦ w098342 f V _
  let γ : Γ(X, V) →ₐ[F] A.v777681 :=
    { (X.germToFunctionField V).hom with commutes' := hγ }
  have w570326 : Function.Injective γ := X.germToFunctionField_injective V
  have w159613 : Polynomial.aeval t (minpoly F (IntermediateField.adjoin.powerBasis hx).gen) = 0 := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen]
    apply w570326
    rw [map_zero, ← Polynomial.aeval_algHom_apply]
    change Polynomial.aeval (X.germToFunctionField V t) _ = 0
    rw [hxt, minpoly.aeval]
  let ι : F⟮x⟯ →ₐ[F] Γ(X, V) := (IntermediateField.adjoin.powerBasis hx).lift t w159613
  let y : Spec (.of F⟮x⟯) ⟶ Spec (.of F) := Spec.map (CommRingCat.ofHom (algebraMap F F⟮x⟯))
  have w512847 : IsIntegral (pullback f y) :=
    pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := f)) _ y
  have hout := (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct F Γ(X, V) F⟮x⟯)).flip

  have hφ : CommRingCat.ofHom (algebraMap F Γ(X, V)) = φ := rfl
  let k : Spec (.of (Γ(X, V) ⊗[F] F⟮x⟯)) ⟶ pullback f y :=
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
  have : IsIntegral (Spec (.of (Γ(X, V) ⊗[F] F⟮x⟯))) := isIntegral_of_isOpenImmersion k
  have : IsDomain (Γ(X, V) ⊗[F] F⟮x⟯) := (affine_isIntegral_iff _).mp this
  let μ := Algebra.TensorProduct.map ι (AlgHom.id F F⟮x⟯)
  have hμ : Function.Injective μ := by
    have hι : Function.Injective ι := ι.toRingHom.injective
    have : Module.Flat F F⟮x⟯ := Module.Flat.of_free
    have := Module.Flat.rTensor_preserves_injective_linearMap (M := F⟮x⟯) ι.toLinearMap hι
    convert this using 1
    exact congrArg DFunLike.coe
      (TensorProduct.ext' fun _ _ ↦ rfl : μ.toLinearMap = ι.toLinearMap.rTensor F⟮x⟯)
  have : IsDomain (F⟮x⟯ ⊗[F] F⟮x⟯) := Function.Injective.isDomain μ hμ
  have : FiniteDimensional F F⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx
  have h1 := w914262 F F⟮x⟯
  rw [IntermediateField.finrank_eq_one_iff, IntermediateField.adjoin_simple_eq_bot_iff,
    IntermediateField.mem_bot] at h1
  exact h1

end w439130.w611278
