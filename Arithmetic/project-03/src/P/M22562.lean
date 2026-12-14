module
public import P.M71587

@[expose] public section

noncomputable section

open w563048.V IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin Pointwise
open scoped WithZero

namespace w655421

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

variable {x : F} (hx : w903725 k x)
include hx

theorem w143389 {y : F} (hy : ∀ P : v921748 k F, 0 ≤ P.v121985 x → 0 ≤ P.v121985 y)
    (hgen : IntermediateField.adjoin k {x, y} = ⊤) (f : F)
    (hf : ∀ P : v921748 k F, 0 ≤ P.v121985 x → 0 ≤ P.v121985 f) :
    Polynomial.aeval y (Polynomial.derivative (minpoly k⟮x⟯ y)) * f ∈ Algebra.adjoin k {x, y} := by
  classical
  have : FiniteDimensional k⟮x⟯ F := w275895 hx.1
  have : Algebra.IsSeparable k⟮x⟯ F := hx.2
  have : UniqueFactorizationMonoid (Algebra.adjoin k {x}) :=
    Transcendental.uniqueFactorizationMonoid_adjoin (h := hx.1)
  have w771466 : IsIntegral (Algebra.adjoin k {x}) y := (v844292 hx y).mpr hy
  have w004698 : IsIntegral (Algebra.adjoin k {x}) f := (v844292 hx f).mpr hf
  have w169777 : IsIntegral k⟮x⟯ y := Algebra.IsIntegral.isIntegral y
  have w291879 : k⟮x⟯⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective k
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top,
      Set.singleton_union]
    exact hgen
  have htop : Algebra.adjoin k⟮x⟯ {y} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic w169777.isAlgebraic, w291879]
    rfl
  have key := traceForm_dualSubmodule_adjoin (Algebra.adjoin k {x}) k⟮x⟯ htop w771466
  have hmem : f ∈ (Algebra.traceForm k⟮x⟯ F).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin (Algebra.adjoin k {x}) {y})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro a ha
    have ha' : IsIntegral (Algebra.adjoin k {x}) a :=
      adjoin_le_integralClosure w771466 ha
    have ht := Algebra.isIntegral_trace (L := k⟮x⟯) (w004698.mul ha')
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ht
    rw [Algebra.traceForm_apply, Submodule.mem_one]
    exact ⟨r, hr⟩
  rw [key, Submodule.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨s, hs, rfl⟩ := hmem
  have w713276 : Polynomial.aeval y (Polynomial.derivative (minpoly k⟮x⟯ y)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable k⟮x⟯ y).aeval_derivative_ne_zero (minpoly.aeval _ _)
  rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ w713276, one_mul, Set.insert_eq,
    Algebra.adjoin_union_eq_adjoin_adjoin]
  exact hs

end w655421
