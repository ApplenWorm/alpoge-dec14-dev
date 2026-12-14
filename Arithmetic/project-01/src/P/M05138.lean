module
public import P.M85453

@[expose] public section

namespace w439130.w611278.v276569

open scoped nonZeroDivisors

private theorem w974927 (A S K L : Type) [CommRing A]
    [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A] [CharZero (FractionRing A)]
    [CommRing S] [IsDomain S] [Algebra A S] [FaithfulSMul A S] [Module.Finite A S]
    [Field K] [Algebra S K] [IsFractionRing S K] [Field L] [Algebra S L] [Algebra K L]
    [IsScalarTower S K L] [FiniteDimensional K L] :
    Module.Finite S (integralClosure S L) := by
  let : Algebra A K := ((algebraMap S K).comp (algebraMap A S)).toAlgebra
  have : IsScalarTower A S K := .of_algebraMap_eq' rfl
  let : Algebra A L := ((algebraMap S L).comp (algebraMap A S)).toAlgebra
  have : IsScalarTower A S L := .of_algebraMap_eq' rfl
  have : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).mpr <|
    (IsFractionRing.injective S K).comp (FaithfulSMul.algebraMap_injective A S)
  let : Algebra (FractionRing A) K := FractionRing.liftAlgebra A K
  let : Algebra (FractionRing A) L :=
    ((algebraMap K L).comp (algebraMap (FractionRing A) K)).toAlgebra
  have : IsScalarTower (FractionRing A) K L := .of_algebraMap_eq' rfl
  have : IsScalarTower A K L := .of_algebraMap_eq' <| by
    rw [IsScalarTower.algebraMap_eq A S K, ← RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq S K L, ← IsScalarTower.algebraMap_eq]
  have : IsScalarTower A (FractionRing A) L := .of_algebraMap_eq' <| by
    rw [IsScalarTower.algebraMap_eq A K L, IsScalarTower.algebraMap_eq A (FractionRing A) K]; rfl
  have : FiniteDimensional (FractionRing A) K := .of_isLocalization A S A⁰
  have : FiniteDimensional (FractionRing A) L := Module.Finite.trans K L
  have : Algebra.IsIntegral A S := Algebra.IsIntegral.of_finite A S
  have : IsIntegralClosure (integralClosure S L) A L :=
    ⟨Subtype.val_injective, fun {x} => ⟨fun hx => ⟨⟨x, hx.tower_top⟩, rfl⟩,
      fun ⟨y, hy⟩ => hy ▸ isIntegral_trans (R := A) _ y.2⟩⟩
  have := IsIntegralClosure.finite A (FractionRing A) L (integralClosure S L)
  exact .of_restrictScalars_finite A S _

theorem w852361 : w478023 := by
  intro k S K L _ _ _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k S
  algebraize [g.toRingHom]
  have : Module.Finite (MvPolynomial (Fin s) k) S := hfin
  have : FaithfulSMul (MvPolynomial (Fin s) k) S :=
    (faithfulSMul_iff_algebraMap_injective _ S).mpr hinj
  exact w974927 (MvPolynomial (Fin s) k) S K L

end w439130.w611278.v276569
