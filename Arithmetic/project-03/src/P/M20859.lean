module
public import P.M77610

@[expose] public section

noncomputable section

namespace w439130.w611278

open CategoryTheory AlgebraicGeometry Limits TensorProduct

private lemma w441637 {F : Type} [Field F] (A : w864268 F)
    {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    hW.fromSpec ≫ A.toOver.hom = Spec.map (CommRingCat.ofHom
      (@algebraMap F Γ(A.toOver.left, W) _ _ (A.w574930 W))) := by
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec A.toOver.hom (isAffineOpen_top _) hW le_top,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  rfl

theorem w047247 : w984126 := by
  intro F _ A σ W hW w752705
  let := σ.toAlgebra
  let := A.w574930 W
  have hint : IsIntegral (pullback A.toOver.hom (Spec.map (CommRingCat.ofHom σ))) :=
    pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := A.toOver.hom))
      ℂ _
  let e : Spec (.of (Γ(A.toOver.left, W) ⊗[F] ℂ)) ≅
      pullback w752705.fromSpec (pullback.fst A.toOver.hom (Spec.map (CommRingCat.ofHom σ))) :=
    (pullbackSpecIso F Γ(A.toOver.left, W) ℂ).symm ≪≫
      pullback.congrHom (w441637 A w752705).symm rfl ≪≫
      (pullbackRightPullbackFstIso _ _ _).symm
  have : IsIntegral (Spec (.of (Γ(A.toOver.left, W) ⊗[F] ℂ))) :=
    isIntegral_of_isOpenImmersion (e.hom ≫ pullback.snd _ _)
  have hd : IsDomain (Γ(A.toOver.left, W) ⊗[F] ℂ) := (affine_isIntegral_iff _).mp this
  exact (Algebra.TensorProduct.comm F ℂ Γ(A.toOver.left, W)).toMulEquiv.isDomain _

end w439130.w611278
