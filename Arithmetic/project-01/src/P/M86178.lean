module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

namespace w439130.w611278

open MvPolynomial

section Field

variable {d : ℕ} {A : Type*} [CommRing A] [IsDomain A] [Algebra (MvPolynomial (Fin d) ℂ) A]
  [FaithfulSMul (MvPolynomial (Fin d) ℂ) A] [Algebra.IsIntegral (MvPolynomial (Fin d) ℂ) A]
  [Algebra.FiniteType (MvPolynomial (Fin d) ℂ) A]

omit [FaithfulSMul (MvPolynomial (Fin d) ℂ) A] in
public theorem w811309 : ∃ θ : A, ∀ a : A,
    (minpoly (MvPolynomial (Fin d) ℂ) a).natDegree ≤
      (minpoly (MvPolynomial (Fin d) ℂ) θ).natDegree := by
  have : Module.Finite (MvPolynomial (Fin d) ℂ) A := Algebra.IsIntegral.finite
  have hbdd : BddAbove (Set.range fun a : A => (minpoly (MvPolynomial (Fin d) ℂ) a).natDegree) :=
    ⟨_, Set.forall_mem_range.2 fun a => minpoly.natDegree_le_spanFinrank _ a⟩
  obtain ⟨θ, hθ⟩ := Nat.sSup_mem (Set.range_nonempty _) hbdd
  refine ⟨θ, fun a => ?_⟩
  have e : (minpoly (MvPolynomial (Fin d) ℂ) θ).natDegree = _ := hθ
  rw [e]
  exact le_csSup hbdd ⟨a, rfl⟩

public theorem w432532 (θ : A)
    (hθ : ∀ a : A, (minpoly (MvPolynomial (Fin d) ℂ) a).natDegree ≤
      (minpoly (MvPolynomial (Fin d) ℂ) θ).natDegree) (a : A) :
    ∃ G : Polynomial (MvPolynomial (Fin d) ℂ),
      Polynomial.aeval θ (Polynomial.derivative (minpoly (MvPolynomial (Fin d) ℂ) θ)) * a =
        Polynomial.aeval θ G := by
  classical
  let K := FractionRing (MvPolynomial (Fin d) ℂ)
  let L := FractionRing A
  let : Algebra K L := FractionRing.liftAlgebra _ L
  have : IsScalarTower (MvPolynomial (Fin d) ℂ) K L := FractionRing.isScalarTower_liftAlgebra _ L
  have : Module.Finite (MvPolynomial (Fin d) ℂ) A := Algebra.IsIntegral.finite
  have : FiniteDimensional K L :=
    .of_isLocalization (MvPolynomial (Fin d) ℂ) A (nonZeroDivisors _)
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have hint : ∀ b : A, IsIntegral (MvPolynomial (Fin d) ℂ) b := fun b =>
    Algebra.IsIntegral.isIntegral b
  have w642536 : ∀ b : A, IsIntegral (MvPolynomial (Fin d) ℂ) (algebraMap A L b) := fun b =>
    (hint b).map (IsScalarTower.toAlgHom (MvPolynomial (Fin d) ℂ) A L)
  have w159613 : ∀ b : A, minpoly K (algebraMap A L b) =
      (minpoly (MvPolynomial (Fin d) ℂ) b).map (algebraMap _ K) := fun b =>
    minpoly.isIntegrallyClosed_eq_field_fractions K L (hint b)
  have w795580 : ∀ b : A, (minpoly K (algebraMap A L b)).natDegree =
      (minpoly (MvPolynomial (Fin d) ℂ) b).natDegree := fun b => by
    rw [w159613 b, (minpoly.monic (hint b)).natDegree_map]
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K L
  obtain ⟨⟨b, _, r, hr, rfl⟩, e⟩ := IsLocalization.surj
    (Algebra.algebraMapSubmonoid A (nonZeroDivisors (MvPolynomial (Fin d) ℂ))) α
  have hk : algebraMap (MvPolynomial (Fin d) ℂ) K r ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ K)).mpr (nonZeroDivisors.ne_zero hr)
  have e' : algebraMap A L b = α * algebraMap K L (algebraMap (MvPolynomial (Fin d) ℂ) K r) := by
    rw [← e, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hb : IntermediateField.adjoin K {algebraMap A L b} = ⊤ := by
    rw [eq_top_iff, ← hα, IntermediateField.adjoin_simple_le_iff]
    have : α = algebraMap K L (algebraMap (MvPolynomial (Fin d) ℂ) K r)⁻¹ * algebraMap A L b := by
      rw [e', map_inv₀, ← mul_assoc, mul_comm _ α, mul_assoc, inv_mul_cancel₀, mul_one]
      exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr hk
    rw [this]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.mem_adjoin_simple_self K _)
  have hfr := (Field.primitive_element_iff_minpoly_natDegree_eq K _).1 hb
  have w606699 : IntermediateField.adjoin K {algebraMap A L θ} = ⊤ := by
    rw [Field.primitive_element_iff_minpoly_natDegree_eq]
    refine le_antisymm (minpoly.natDegree_le _) ?_
    rw [← hfr, w795580, w795580]
    exact hθ b
  have hadj : Algebra.adjoin K {algebraMap A L θ} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic _), w606699, IntermediateField.top_toSubalgebra]
  have hmem : algebraMap A L a ∈ (Algebra.traceForm K L).dualSubmodule
      (Subalgebra.toSubmodule
        (Algebra.adjoin (MvPolynomial (Fin d) ℂ) {algebraMap A L θ})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro y hy
    have hy' : IsIntegral (MvPolynomial (Fin d) ℂ) y := adjoin_le_integralClosure (w642536 θ) hy
    obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.1
      (Algebra.isIntegral_trace (L := K) ((w642536 a).mul hy'))
    exact Submodule.mem_one.mpr ⟨c, by rw [Algebra.traceForm_apply]; exact hc⟩
  rw [traceForm_dualSubmodule_adjoin (MvPolynomial (Fin d) ℂ) K hadj (w642536 θ)] at hmem
  obtain ⟨w, hw, hwz⟩ := Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.mp hmem
  have w713276 : Polynomial.aeval (algebraMap A L θ)
      (Polynomial.derivative (minpoly K (algebraMap A L θ))) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable K _).aeval_derivative_ne_zero (minpoly.aeval _ _)
  rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_singleton_eq_range_aeval] at hw
  obtain ⟨G, rfl⟩ := hw
  refine ⟨G, IsFractionRing.injective A L ?_⟩
  have w197245 : Polynomial.aeval (algebraMap A L θ)
      (Polynomial.derivative (minpoly K (algebraMap A L θ))) =
      algebraMap A L (Polynomial.aeval θ
        (Polynomial.derivative (minpoly (MvPolynomial (Fin d) ℂ) θ))) := by
    rw [w159613 θ, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap,
      Polynomial.aeval_algebraMap_apply]
  rw [map_mul, ← w197245, ← hwz, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ w713276, one_mul]
  exact Polynomial.aeval_algebraMap_apply L θ G

end Field

end w439130.w611278
