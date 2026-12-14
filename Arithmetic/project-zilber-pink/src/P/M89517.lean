module
public import Mathlib.RingTheory.Smooth.IntegralClosure
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Flat.TorsionFree

@[expose] public section

noncomputable section

namespace w439130.w056416

open TensorProduct

theorem w443391 {P C : Type*} [CommRing P] [IsDomain P] [IsIntegrallyClosed P]
    [CommRing C] [IsDomain C] [Algebra P C] [Algebra.Etale P C] : IsIntegrallyClosed C := by
  let K := FractionRing P
  let M := Algebra.algebraMapSubmonoid C (nonZeroDivisors P)
  have hM : M ≤ nonZeroDivisors C := by
    rintro _ ⟨p, hp, rfl⟩
    refine mem_nonZeroDivisors_of_ne_zero fun h0 ↦ one_ne_zero (α := C) ?_
    have hreg : IsSMulRegular C p := Module.Flat.isSMulRegular_of_isRegular
      (.of_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hp))
    exact hreg (by simp [Algebra.smul_def, h0] : p • (1 : C) = p • (0 : C))
  have : IsDomain (C ⊗[P] K) := IsLocalization.isDomain_of_le_nonZeroDivisors (M := M) _ hM
  have : IsDomain (K ⊗[P] C) :=
    MulEquiv.isDomain (C ⊗[P] K) (Algebra.TensorProduct.comm P K C).toMulEquiv
  have : Module.Finite K (K ⊗[P] C) := Algebra.FormallyUnramified.finite_of_free K _
  have hF : IsField (C ⊗[P] K) :=
    MulEquiv.isField (isField_of_isIntegral_of_isField' (R := K) (S := K ⊗[P] C)
      (Field.toIsField K)) (Algebra.TensorProduct.comm P C K).toMulEquiv
  let _ := hF.toField
  have hinj : Function.Injective (algebraMap C (C ⊗[P] K)) := IsLocalization.injective (M := M) _ hM
  have : IsFractionRing C (C ⊗[P] K) :=
    IsLocalization.of_le M _ hM fun r hr ↦
      IsUnit.mk0 _ ((map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero hr))
  rw [isIntegrallyClosed_iff (C ⊗[P] K)]
  intro x hx
  obtain ⟨t, ht⟩ :=
    (TensorProduct.toIntegralClosure_bijective_of_smooth (R := P) (S := C) (B := K)).2 ⟨x, hx⟩
  have hmem : ∀ t : C ⊗[P] integralClosure P K, ∃ y : C,
      algebraMap C (C ⊗[P] K) y = (TensorProduct.toIntegralClosure P C K t : C ⊗[P] K) := by
    intro t
    induction t with
    | tmul y z =>
      obtain ⟨p, hp⟩ : (z : K) ∈ (⊥ : Subalgebra P K) := by
        rw [← IsIntegrallyClosed.integralClosure_eq_bot P K]; exact z.2
      refine ⟨p • y, ?_⟩
      simp [TensorProduct.toIntegralClosure, ← hp, Algebra.algebraMap_eq_smul_one,
        Algebra.TensorProduct.one_def, TensorProduct.smul_tmul']
    | add u v hu w573381 =>
      obtain ⟨a, ha⟩ := hu
      obtain ⟨b, hb⟩ := w573381
      exact ⟨a + b, by simp [ha, hb]⟩
  obtain ⟨y, hy⟩ := hmem t
  exact ⟨y, by rw [hy, ht]⟩

end w439130.w056416
