module
public import P.M96147
public import P.M99488
public import P.M78151

@[expose] public section

noncomputable section

namespace w439130.w611278.w681870.w901816

open NumberField
open scoped TensorProduct

public theorem w157188 : w967090 := by
  intro L K _ _ _ _ L₁ _ _ _ g x hK hx
  have : FiniteDimensional L L₁ := Module.Finite.of_restrictScalars_finite ℚ L L₁
  have hT : IsField (K ⊗[L] L₁) :=
    w304846.w144675 fun y hy => hK y hy.isAlgebraic
  letI : Field (K ⊗[L] L₁) := hT.toField
  letI i₁ : Algebra L₁ (K ⊗[L] L₁) :=
    (Algebra.TensorProduct.includeRight : L₁ →ₐ[L] K ⊗[L] L₁).toRingHom.toAlgebra
  letI iK : Algebra K (K ⊗[L] L₁) :=
    (Algebra.TensorProduct.includeLeftRingHom : K →+* K ⊗[L] L₁).toAlgebra
  have hpq : (algebraMap L₁ (K ⊗[L] L₁)).comp (algebraMap L L₁) =
      (algebraMap K (K ⊗[L] L₁)).comp (algebraMap L K) := by
    ext l
    change (1 : K) ⊗ₜ[L] algebraMap L L₁ l = algebraMap L K l ⊗ₜ[L] (1 : L₁)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one (A := K), TensorProduct.tmul_smul,
      TensorProduct.smul_tmul']
  have w005232 : Subfield.closure (Set.range (algebraMap L₁ (K ⊗[L] L₁)) ∪
      Set.range (algebraMap K (K ⊗[L] L₁))) = ⊤ := by
    rw [eq_top_iff]
    rintro z -
    induction z using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul k l =>
      have h : k ⊗ₜ[L] l = algebraMap K (K ⊗[L] L₁) k * algebraMap L₁ (K ⊗[L] L₁) l := by
        change k ⊗ₜ[L] l = (k ⊗ₜ[L] (1 : L₁)) * ((1 : K) ⊗ₜ[L] l)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [h]
      exact mul_mem (Subfield.subset_closure (Or.inr ⟨k, rfl⟩)) (Subfield.subset_closure (Or.inl ⟨l, rfl⟩))
    | add a b ha hb => exact add_mem ha hb
  have hcomp := w217716.w796349.w369136 (algebraMap L₁ (K ⊗[L] L₁))
    (algebraMap K (K ⊗[L] L₁)) hK hpq w005232
  refine ⟨K ⊗[L] L₁, inferInstance, i₁, iK, hcomp, ?_⟩
  haveI : @IsScalarTower L K (K ⊗[L] L₁) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun l => by rw [Algebra.TensorProduct.algebraMap_apply]; rfl
  haveI : @IsScalarTower L L₁ (K ⊗[L] L₁) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun l => by
      rw [Algebra.TensorProduct.algebraMap_apply]; exact (RingHom.congr_fun hpq l).symm
  have htop := w217716.w115538.w994791 (algebraMap L L₁) hcomp
  have hinj : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K (K ⊗[L] L₁))
      (IsScalarTower.toAlgHom L L₁ (K ⊗[L] L₁))) :=
    w304846.w950644 hT (Algebra.TensorProduct.productMap _ _).toRingHom
  exact w150362.w158905 x hx hinj htop

end w439130.w611278.w681870.w901816
