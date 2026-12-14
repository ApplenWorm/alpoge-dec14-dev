import P.M06805

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries IntermediateField.algebraAdjoinAdjoin

namespace w439130.w705092.Field

variable {F K : Type} [Field F] [Field K] [Algebra F K] {φ : K} (hφ : Transcendental F φ)
include hφ

theorem w728531 {f : K} (hf : IsIntegral (Algebra.adjoin F {φ}) f) (i : ℕ) :
    ((minpoly F⟮φ⟯ f).coeff i).1 ∈ Algebra.adjoin F {φ} := by
  have : IsIntegrallyClosed (Algebra.adjoin F {φ}) :=
    .of_equiv (Polynomial.algEquivOfTranscendental F φ hφ).toRingEquiv
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' F⟮φ⟯ hf, Polynomial.coeff_map]
  exact ((minpoly (Algebra.adjoin F {φ}) f).coeff i).2

theorem w065794 [CharZero F] [FiniteDimensional F⟮φ⟯ K] (O : Subring F) [IsDiscreteValuationRing O]
    [IsFractionRing O F] : Module.Finite (Algebra.adjoin O {φ}) (integralClosure (Algebra.adjoin O {φ}) K) := by
  have hφ' : Transcendental O φ := hφ.restrictScalars Subtype.val_injective
  have e := (Polynomial.algEquivOfTranscendental O φ hφ').toRingEquiv
  have : IsIntegrallyClosed (Algebra.adjoin O {φ}) := .of_equiv e
  have : IsNoetherianRing (Algebra.adjoin O {φ}) := isNoetherianRing_of_ringEquiv _ e
  have hle : Algebra.adjoin O {φ} ≤ F⟮φ⟯.toSubalgebra.restrictScalars O :=
    Algebra.adjoin_le (by simp)
  let : Algebra (Algebra.adjoin O {φ}) F⟮φ⟯ := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (Algebra.adjoin O {φ}) F⟮φ⟯ K := .of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul (Algebra.adjoin O {φ}) F⟮φ⟯ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (Subalgebra.inclusion_injective hle)
  have : IsFractionRing (Algebra.adjoin O {φ}) F⟮φ⟯ := .of_field _ _ fun z => by
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := Algebra.adjoin F {φ}) z
    obtain ⟨s, hs⟩ := multiple_mem_adjoin_of_mem_localization_adjoin (nonZeroDivisors O) F _ _ p.2
    obtain ⟨t, ht⟩ := multiple_mem_adjoin_of_mem_localization_adjoin (nonZeroDivisors O) F _ _ q.2
    refine ⟨t.1 • ⟨_, hs⟩, s.1 • ⟨_, ht⟩, Subtype.ext ?_⟩
    have h (s : nonZeroDivisors O) : algebraMap O K s.1 ≠ 0 := by
      simp [IsScalarTower.algebraMap_apply O F K]
    change p.1 / q.1 = (t.1 • s.1 • p.1) / (s.1 • t.1 • q.1)
    simp only [Algebra.smul_def]
    rw [mul_left_comm, mul_div_mul_left _ _ (h s), mul_div_mul_left _ _ (h t)]
  have : CharZero F⟮φ⟯ := algebraRat.charZero _
  exact IsIntegralClosure.finite _ F⟮φ⟯ K _

end w439130.w705092.Field
