module
public import P.M23131

@[expose] public section

noncomputable section

namespace w439130.w611278.w681870.w042521

open CategoryTheory AlgebraicGeometry

variable {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : w864268 L} (𝒩 : w611878 A R)

theorem w503651 {z : 𝒩.left} (h : w422649 𝒩 ⤳ z) (U : 𝒩.left.Opens) (hz : z ∈ U)
    (s : Γ(𝒩.left, U)) :
    (w199089 𝒩 h).hom (𝒩.left.presheaf.germ U z hz s) =
      A.toOver.left.presheaf.germ (𝒩.w630204 ⁻¹ᵁ U) (genericPoint _) (h.mem_open U.isOpen hz)
        (𝒩.w630204.app U s) := by
  have e : 𝒩.left.presheaf.germ U z hz ≫ w199089 𝒩 h = 𝒩.w630204.app U ≫
      A.toOver.left.presheaf.germ (𝒩.w630204 ⁻¹ᵁ U) (genericPoint _) (h.mem_open U.isOpen hz) := by
    rw [w199089]
    erw [TopCat.Presheaf.germ_stalkSpecializes_assoc]
    exact Scheme.Hom.germ_stalkMap _ _ _ _
  exact congrArg (fun f => f.hom s) e

theorem w417296 : IsAffineHom 𝒩.w630204 :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom) 𝒩.isPullback.flip
    inferInstance

theorem w483755 [IsDomain R] (w333706 : Function.Injective (algebraMap R L)) :
    IsSchemeTheoreticallyDominant 𝒩.w630204 := by
  have : Smooth 𝒩.hom := 𝒩.smooth
  haveI : IsDominant (Spec.map (CommRingCat.ofHom (algebraMap R L))) := by
    rw [isDominant_iff]
    refine dense_iff_closure_eq.mpr (Set.eq_univ_of_forall fun p => ?_)
    have hb : Spec.map (CommRingCat.ofHom (algebraMap R L)) (⊥ : PrimeSpectrum L) = (⊥ : PrimeSpectrum R) :=
      PrimeSpectrum.ext (Ideal.comap_bot_of_injective _ w333706)
    have hmem : (⊥ : PrimeSpectrum R) ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap R L))) :=
      ⟨_, hb⟩
    exact closure_mono (Set.singleton_subset_iff.mpr hmem)
      (specializes_iff_mem_closure.mp ((PrimeSpectrum.le_iff_specializes _ _).mp bot_le))
  haveI : IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom (algebraMap R L))) :=
    .of_isDominant _
  exact .of_isPullback 𝒩.isPullback.flip

end w439130.w611278.w681870.w042521
