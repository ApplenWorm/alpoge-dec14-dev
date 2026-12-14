module
public import Mathlib

@[expose] public section

namespace w387988.w607049

theorem w979260 {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) :
    ∃ D' : Derivation R (FractionRing A) (FractionRing A),
      ∀ a, D' (algebraMap A (FractionRing A) a) = algebraMap A (FractionRing A) (D a) := by
  have : Algebra.FormallyEtale A (FractionRing A) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  let φ : Ω[FractionRing A⁄R] →ₗ[FractionRing A] FractionRing A :=
    (TensorProduct.AlgebraTensorModule.rid A (FractionRing A) (FractionRing A)).toLinearMap ∘ₗ
      (D.liftKaehlerDifferential.baseChange (FractionRing A)) ∘ₗ
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A (FractionRing A)).symm.toLinearMap
  refine ⟨φ.compDer (KaehlerDifferential.D R (FractionRing A)), fun a => ?_⟩
  simp [φ, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    Algebra.smul_def]

end w387988.w607049
