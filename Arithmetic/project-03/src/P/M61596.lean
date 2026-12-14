import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w691136

open Polynomial TensorProduct

variable {A B K : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
  [Algebra A B] [Algebra.Etale A B]

theorem v109856 : Function.Injective (algebraMap A B) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra h0
  have hreg : IsSMulRegular B a :=
    Module.Flat.isSMulRegular_of_isRegular (IsRegular.of_ne_zero' h0)
  have h1 : a • (1 : B) = a • 0 := by rw [Algebra.smul_def, ha, zero_mul, smul_zero]
  exact one_ne_zero (hreg h1)

theorem v018296 [IsIntegrallyClosed A] [Field K] [Algebra B K] [IsFractionRing B K] :
    IsIntegrallyClosed B := by
  let L := FractionRing A
  let C := B ⊗[A] L
  let M := Algebra.algebraMapSubmonoid B (nonZeroDivisors A)
  have hinj := v109856 (A := A) (B := B)
  have hM : M ≤ nonZeroDivisors B := by
    rintro _ ⟨a, ha, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero
      ((map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero ha))
  have : IsLocalization M C := IsLocalization.tensor (S := B) L (nonZeroDivisors A)
  have hunit : ∀ y : M, IsUnit (algebraMap B K y) := fun y =>
    IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective B K)).mpr
      (nonZeroDivisors.ne_zero (hM y.2)))
  let i : C →+* K := IsLocalization.lift (M := M) (S := C) hunit
  have hi : ∀ b : B, i (algebraMap B C b) = algebraMap B K b := IsLocalization.lift_eq hunit
  have w730235 : Function.Injective (algebraMap B C) := IsLocalization.injective C hM
  have w314531 : Function.Injective i := by
    rw [IsLocalization.lift_injective_iff]
    intro x y
    rw [w730235.eq_iff, (IsFractionRing.injective B K).eq_iff]
  have : IsDomain C := w314531.isDomain i
  have w291879 : IsField C := by
    let e : L ⊗[A] B ≃ₐ[A] C := Algebra.TensorProduct.comm A L B
    have : IsDomain (L ⊗[A] B) := e.injective.isDomain e.toRingHom
    have : Module.Finite L (L ⊗[A] B) := Algebra.FormallyUnramified.finite_of_free L _
    exact MulEquiv.isField (isField_of_isIntegral_of_isField' (R := L) (S := L ⊗[A] B)
      (Field.toIsField L)) e.toMulEquiv.symm
  have hsurj : ∀ x : K, ∃ y, i y = x := by
    intro x
    obtain ⟨b, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := B) x
    obtain ⟨u, hu⟩ := w291879.mul_inv_cancel (a := algebraMap B C c) (by
      rw [Ne, ← map_zero (algebraMap B C), w730235.eq_iff]; exact nonZeroDivisors.ne_zero hc)
    refine ⟨algebraMap B C b * u, ?_⟩
    have h1 : algebraMap B K c * i u = 1 := by rw [← hi, ← map_mul, hu, map_one]
    rw [map_mul, hi, div_eq_mul_inv, eq_inv_of_mul_eq_one_right h1]
  have key : ∀ w : B ⊗[A] integralClosure A L, ∃ b : B, algebraMap B C b =
      Algebra.TensorProduct.map (AlgHom.id B B) (integralClosure A L).val w := by
    intro w
    induction w with
    | tmul b c =>
      obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp c.2
      refine ⟨a • b, ?_⟩
      rw [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, Subalgebra.coe_val, ← ha,
        Algebra.algebraMap_eq_smul_one (A := L), TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', Algebra.TensorProduct.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
    | add w w' h h' =>
      obtain ⟨b, hb⟩ := h
      obtain ⟨b', hb'⟩ := h'
      exact ⟨b + b', by rw [map_add, hb, hb', map_add]⟩
  refine (isIntegrallyClosed_iff K).mpr fun {x} hx => ?_
  obtain ⟨y, rfl⟩ := hsurj x
  let f : C →ₐ[B] K := { i with commutes' := hi }
  have hy : IsIntegral B y := (isIntegral_algHom_iff f w314531).mp hx
  obtain ⟨w, hw⟩ :=
    (TensorProduct.toIntegralClosure_bijective_of_smooth (R := A) (S := B) (B := L)).2 ⟨y, hy⟩
  obtain ⟨b, hb⟩ := key w
  refine ⟨b, ?_⟩
  have hw' : (TensorProduct.toIntegralClosure A B L w : C) = y := congrArg Subtype.val hw
  rw [← hi, hb, ← hw']
  rfl

end w691136

theorem w691136 : w617566 := by
  intro R K _ _ _ _ _ _ B z ⟨hfr, hz, het⟩
  let φ : Polynomial R →+* B :=
    (Polynomial.aeval (⟨z, hz⟩ : B) : Polynomial R →ₐ[R] B).toRingHom
  let _ : Algebra (Polynomial R) B := φ.toAlgebra
  have : Algebra.Etale (Polynomial R) B := het
  have : IsScalarTower R (Polynomial R) B := IsScalarTower.of_algebraMap_eq fun r => by
    simp [φ, RingHom.algebraMap_toAlgebra]
  have : Algebra.FiniteType R B :=
    Algebra.FiniteType.trans (S := Polynomial R) inferInstance inferInstance
  refine ⟨Algebra.FiniteType.isNoetherianRing R B,
    w691136.v018296 (A := Polynomial R) (K := K), inferInstance, ?_⟩
  rintro ⟨p, hp0, hp⟩
  have hinj := w691136.v109856 (A := Polynomial R) (B := B)
  apply hp0
  apply hinj
  rw [map_zero]
  apply Subtype.ext
  simpa [RingHom.algebraMap_toAlgebra, φ, Polynomial.aeval_subalgebra_coe] using hp

end w439130.w285463
