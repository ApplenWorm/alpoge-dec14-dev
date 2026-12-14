module
public import P.M41613
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.RationalRoot

@[expose] public section

noncomputable section
namespace w439130.w534333
open Polynomial IntermediateField.algebraAdjoinAdjoin w439130.V.w618655

namespace v215566

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem w020284 {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) :
    IsIntegrallyClosed (ring z) := by
  haveI : UniqueFactorizationMonoid (ring z) :=
    hz.aevalEquiv.toMulEquiv.uniqueFactorizationMonoid inferInstance
  infer_instance

def w699072 (z : Fin n → K) : MvPolynomial (Fin n) ℤ →+* ring z :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) fun i => ⟨z i, Algebra.subset_adjoin ⟨i, rfl⟩⟩

theorem w728578 (z : Fin n → K) :
    (algebraMap (ring z) K).comp (w699072 z) = (MvPolynomial.aeval z).toRingHom :=
  MvPolynomial.ringHom_ext (fun r => by simp [w699072]) fun i => by simp [w699072]

theorem w253281 (z : Fin n → K) (y : K) (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    aeval y (P.map (w699072 z)) = w492717 z y P := by
  rw [aeval_def, eval₂_map, w728578]
  rfl

theorem w663982 {z : Fin n → K} {y x : K} (hx : x ∈ Algebra.adjoin (ring z) {y}) :
    x ∈ Algebra.adjoin ℚ (insert y (Set.range z)) := by
  rw [Set.insert_eq, Set.union_comm, Algebra.adjoin_union_eq_adjoin_adjoin]
  exact hx

end v215566

open v215566 in
public theorem w387758 : v215566 := by
  intro K _ _ n z y W hz hW b hb
  obtain ⟨w295639, w432456, -, hgen⟩ := hW
  haveI := w020284 hz
  have hyA : IsIntegral (ring z) y :=
    ⟨W.map (w699072 z), w295639.map _, by rw [← aeval_def, w253281, w432456]⟩
  have w726112 : IsIntegral (gen z) y := hyA.tower_top
  have w181343 : Set.range (fun o : Option (Fin n) => o.elim y z) = Set.range z ∪ {y} := by
    ext x
    simp only [Set.mem_range, Option.exists, Option.elim, Set.mem_union, Set.mem_singleton_iff]
    tauto
  have htop : IntermediateField.adjoin (gen z) {y} = ⊤ := by
    apply IntermediateField.restrictScalars_injective ℚ
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top, ← w181343]
    exact hgen
  have halg : Algebra.adjoin (gen z) {y} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic w726112.isAlgebraic, htop,
      IntermediateField.top_toSubalgebra]
  haveI : FiniteDimensional (gen z) K :=
    ⟨by rw [← Algebra.top_toSubmodule, ← halg]; exact w726112.fg_adjoin_singleton⟩
  have w637352 := traceForm_dualSubmodule_adjoin (ring z) (gen z) halg hyA
  have hb' : b ∈ (Algebra.traceForm (gen z) K).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin (ring z) {y})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro a ha
    rw [Subalgebra.mem_toSubmodule] at ha
    obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      (Algebra.isIntegral_trace (R := ring z) (L := gen z) (hb.mul (adjoin_le_integralClosure hyA ha)))
    rw [Algebra.traceForm_apply, Submodule.mem_one]
    exact ⟨c, hc⟩
  rw [w637352, Submodule.mem_smul_pointwise_iff_exists] at hb'
  obtain ⟨a, ha, rfl⟩ := hb'
  rw [Subalgebra.mem_toSubmodule] at ha
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' (gen z) hyA, derivative_map,
    aeval_map_algebraMap]
  obtain ⟨ν, hν⟩ := minpoly.isIntegrallyClosed_dvd hyA
    (p := W.map (w699072 z)) (by rw [w253281]; exact w432456)
  have w197245 : w492717 z y W.derivative =
      aeval y (derivative (minpoly (ring z) y)) * aeval y ν := by
    rw [← w253281, ← derivative_map, hν, derivative_mul, map_add, map_mul, map_mul,
      minpoly.aeval, zero_mul, add_zero]
  set c := aeval y (derivative (minpoly (ring z) y))
  have hca : c * (c⁻¹ • a) ∈ Algebra.adjoin (ring z) {y} := by
    by_cases hc : c = 0
    · rw [hc, zero_mul]; exact zero_mem _
    · rwa [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  rw [w197245, mul_comm c, mul_assoc]
  exact w663982 (mul_mem (aeval_mem_adjoin_singleton _ _) hca)

end w439130.w534333
