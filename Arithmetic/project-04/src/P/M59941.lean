import P.M45419
import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.MvPolynomial

noncomputable section

open scoped TensorProduct

namespace w439130.w772194.w739462

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem w341213 {k L C ι : Type*} [Field k] [Field L]
    [Algebra k L] [CommRing C] [IsDomain C] [Algebra k C] {v : ι → L}
    (w573381 : AlgebraicIndependent k v) :
    IsDomain (C ⊗[k] IntermediateField.adjoin k (Set.range v)) := by
  have hC : Function.Injective (algebraMap k C) := (algebraMap k C).injective
  have : IsDomain (C ⊗[k] Algebra.adjoin k (Set.range v)) :=
    MulEquiv.isDomain (MvPolynomial ι C)
      ((Algebra.TensorProduct.congr AlgEquiv.refl w573381.aevalEquiv.symm).trans
        (MvPolynomial.algebraTensorAlgEquiv k C)).toMulEquiv
  have hM : (nonZeroDivisors (Algebra.adjoin k (Set.range v))).map
      (Algebra.TensorProduct.includeRight (R := k) (A := C)) ≤
      nonZeroDivisors (C ⊗[k] Algebra.adjoin k (Set.range v)) := by
    rintro _ ⟨p, hp, rfl⟩
    refine mem_nonZeroDivisors_of_ne_zero fun h =>
      nonZeroDivisors.ne_zero (M₀ := Algebra.adjoin k (Set.range v)) hp ?_
    exact Algebra.TensorProduct.includeRight_injective hC (by simpa using h)
  have := IsLocalization.isDomain_localization hM
  exact MulEquiv.isDomain _
    (IsLocalization.tensorProductEquivOfMapIncludeRight k C
      (nonZeroDivisors (Algebra.adjoin k (Set.range v)))
      (IntermediateField.adjoin k (Set.range v))
      (Localization ((nonZeroDivisors (Algebra.adjoin k (Set.range v))).map
        (Algebra.TensorProduct.includeRight (R := k) (A := C))))).toMulEquiv

theorem w349003 (k C L : Type*) [Field k] [CharZero k]
    [CommRing C] [IsDomain C] [Algebra k C] [Field L] [Algebra k L] [Algebra.EssFiniteType k L] :
    IsReduced (C ⊗[k] L) := by
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k L
  set F := IntermediateField.adjoin k (Set.range ((↑) : s → L))
  have : Algebra.IsSeparable F L := by convert! hsep <;> simp
  have : IsDomain (C ⊗[k] F) := w341213 hs.1
  have : IsDomain (F ⊗[k] C) :=
    MulEquiv.isDomain (C ⊗[k] F) (Algebra.TensorProduct.comm k F C).toMulEquiv
  have : Algebra.FormallyUnramified F L := .of_isSeparable F L
  have : Algebra.EssFiniteType F L := .of_comp k F L
  have : IsReduced (FractionRing (F ⊗[k] C) ⊗[F] L) :=
    Algebra.FormallyUnramified.isReduced_of_field (FractionRing (F ⊗[k] C))
      (FractionRing (F ⊗[k] C) ⊗[F] L)
  let e : C ⊗[k] L ≃+* L ⊗[F] (F ⊗[k] C) :=
    (Algebra.TensorProduct.comm k C L).toRingEquiv.trans
      (Algebra.TensorProduct.cancelBaseChange k F L L C).symm.toRingEquiv
  let g : L ⊗[F] (F ⊗[k] C) →ₐ[F] FractionRing (F ⊗[k] C) ⊗[F] L :=
    (Algebra.TensorProduct.comm F L (FractionRing (F ⊗[k] C))).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id F L)
        (IsScalarTower.toAlgHom F (F ⊗[k] C) (FractionRing (F ⊗[k] C))))
  have hg : Function.Injective g :=
    (Algebra.TensorProduct.comm F L _).injective.comp
      (Module.Flat.lTensor_preserves_injective_linearMap _
        (IsFractionRing.injective (F ⊗[k] C) (FractionRing (F ⊗[k] C))))
  exact isReduced_of_injective (g.toRingHom.comp e.toRingHom) (hg.comp e.injective)

theorem w413744 (k B : Type) [Field k] [Algebra k ℂ] [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra.FiniteType k B] : IsReduced (TensorProduct k ℂ B) := by
  have : CharZero k := (algebraMap k ℂ).charZero
  have : Algebra.EssFiniteType B (FractionRing B) :=
    .of_isLocalization (FractionRing B) (nonZeroDivisors B)
  have : Algebra.EssFiniteType k (FractionRing B) := .comp k B (FractionRing B)
  have := w349003 k ℂ (FractionRing B)
  exact isReduced_of_injective
    (Algebra.TensorProduct.map (AlgHom.id k ℂ) (IsScalarTower.toAlgHom k B (FractionRing B)))
    (Module.Flat.lTensor_preserves_injective_linearMap _
      (IsFractionRing.injective B (FractionRing B)))

end w439130.w772194.w739462
