module
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.FiniteType
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.Jacobson.Ring

@[expose] public section

namespace w729997

open scoped TensorProduct

theorem w729017 (A U Ω : Type*) [CommRing A] [CommRing U]
    [Field Ω] [IsAlgClosed Ω] [Algebra A U] [Algebra A Ω] [FaithfulSMul A Ω]
    [Algebra.FiniteType A U] (h : IsEmpty (U →ₐ[A] Ω)) :
    ∃ a : A, a ≠ 0 ∧ algebraMap A U a = 0 := by
  classical
  have hinj : Function.Injective (algebraMap A Ω) := FaithfulSMul.algebraMap_injective A Ω
  have : IsDomain A := hinj.isDomain _
  by_contra w713276
  push Not at w713276
  let K := FractionRing A
  let : Algebra K Ω := FractionRing.liftAlgebra A Ω
  have : IsScalarTower A K Ω := FractionRing.isScalarTower_liftAlgebra A Ω
  have : Nontrivial (K ⊗[A] U) := by
    let : Algebra U (K ⊗[A] U) := Algebra.TensorProduct.rightAlgebra
    by_contra hV
    rw [not_nontrivial_iff_subsingleton,
      IsLocalization.subsingleton_iff (M := Algebra.algebraMapSubmonoid U (nonZeroDivisors A))]
      at hV
    obtain ⟨a, ha, ha0⟩ := hV
    exact w713276 a (nonZeroDivisors.ne_zero ha) ha0
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (K ⊗[A] U)
  let := Ideal.Quotient.field m
  have : Algebra.FiniteType K (K ⊗[A] U ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K m)
      Ideal.Quotient.mk_surjective
  have := finite_of_finite_type_of_isJacobsonRing K (K ⊗[A] U ⧸ m)
  let φ : (K ⊗[A] U ⧸ m) →ₐ[K] Ω := IsAlgClosed.lift
  exact h.false (((φ.restrictScalars A).comp ((Ideal.Quotient.mkₐ K m).restrictScalars A)).comp
    Algebra.TensorProduct.includeRight)

end w729997
