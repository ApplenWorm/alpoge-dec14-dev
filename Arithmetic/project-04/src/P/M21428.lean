module
public import P.M96168

@[expose] public section

noncomputable section
namespace w439130.w843312

open nonZeroDivisors

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

theorem w770482 : w562101 := by
  intro A B _ _ _ _ _ _ _ _ _ _ p _ P _ e hp he hPe w755133
  obtain ⟨Q, hQ⟩ := hPe
  have hp' : p.map (algebraMap A B) ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective A B)).not.mpr hp
  have w417569 : P ≠ ⊥ := by
    rintro rfl
    apply hp'
    rw [hQ, ← Ideal.zero_eq_bot, zero_pow he.ne', zero_mul]
  have hPQ : ¬ P ∣ Q := by
    rintro ⟨R, rfl⟩
    exact w755133 ⟨R, by rw [hQ, pow_succ, mul_assoc]⟩
  have w371800 : Prime P := (Ideal.prime_iff_isPrime w417569).mpr inferInstance
  have hcop : IsCoprime (P ^ e) Q := by
    rw [← w371800.irreducible.gcd_eq_one_iff, ← Ideal.isCoprime_iff_gcd] at hPQ
    exact hPQ.pow_left
  have : CharZero A := algebraRat.charZero A
  have : CharZero (FractionRing A) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective A (FractionRing A))
  have : IsLocalization (Algebra.algebraMapSubmonoid B A⁰) (FractionRing B) :=
    IsIntegralClosure.isLocalization _ (FractionRing A) _ _
  have : FiniteDimensional (FractionRing A) (FractionRing B) := .of_isLocalization A B A⁰
  have : Algebra.IsSeparable (FractionRing A) (FractionRing B) := inferInstance
  let := Ideal.Quotient.field p
  have : CharZero (A ⧸ p) := algebraRat.charZero (A ⧸ p)
  let : Algebra (A ⧸ p) (B ⧸ P ^ e) := Ideal.Quotient.algebraQuotientOfLEComap (by
    rw [← Ideal.map_le_iff_le_comap, hQ]
    exact Ideal.mul_le_left)
  let : Algebra (A ⧸ p) (B ⧸ Q) := Ideal.Quotient.algebraQuotientOfLEComap (by
    rw [← Ideal.map_le_iff_le_comap, hQ]
    exact Ideal.mul_le_right)
  have : IsScalarTower A (A ⧸ p) (B ⧸ P ^ e) := .of_algebraMap_eq' rfl
  have : IsScalarTower A (A ⧸ p) (B ⧸ Q) := .of_algebraMap_eq' rfl
  have : Module.Finite (A ⧸ p) (B ⧸ P ^ e) := .of_restrictScalars_finite A _ _
  have : Module.Finite (A ⧸ p) (B ⧸ Q) := .of_restrictScalars_finite A _ _
  have : Nontrivial (B ⧸ P ^ e) :=
    Ideal.Quotient.nontrivial_iff.mpr
      (ne_top_of_le_ne_top (Ideal.IsPrime.ne_top ‹_›) (Ideal.pow_le_self he.ne'))
  let f : (B ⧸ p.map (algebraMap A B)) ≃ₐ[A ⧸ p] ((B ⧸ P ^ e) × B ⧸ Q) :=
    { __ := (Ideal.quotEquivOfEq hQ).trans (Ideal.quotientMulEquivQuotientProd (P ^ e) Q hcop),
      commutes' := Quotient.ind fun _ ↦ rfl }
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (f.symm (1, 0))
  refine not_dvd_differentIdeal_of_intTrace_not_mem A (P ^ e) Q hQ.symm x ?_ ?_
  · have := congr((f $hx).2)
    simp only [AlgEquiv.apply_symm_apply] at this
    simpa [f, Ideal.Quotient.eq_zero_iff_mem] using this
  · rw [← Ideal.Quotient.eq_zero_iff_mem, ← Algebra.trace_quotient_eq_of_isDedekindDomain,
      hx, Algebra.trace_eq_of_algEquiv, Algebra.trace_prod_apply, map_zero, add_zero,
      ← map_one (algebraMap (A ⧸ p) (B ⧸ P ^ e)), Algebra.trace_algebraMap, nsmul_one]
    exact Nat.cast_ne_zero.mpr Module.finrank_pos.ne'

end w439130.w843312
