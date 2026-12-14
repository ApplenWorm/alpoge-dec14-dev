import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

open Polynomial

namespace w439130.w733592.w406535

private noncomputable def w677221 (E L : Type) [Field E] [Field L] [Algebra E L] (t : L)
    (ht : Transcendental E t) :
    Derivation E (Algebra.adjoin E {t}) (Algebra.adjoin E {t}) :=
  Derivation.mk' ((algEquivOfTranscendental E t ht).toLinearMap ∘ₗ Polynomial.derivative ∘ₗ
    (algEquivOfTranscendental E t ht).symm.toLinearMap) (by
    intro a b
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgEquiv.toLinearMap_apply, map_mul,
      derivative_mul, map_add, AlgEquiv.apply_symm_apply, smul_eq_mul]
    ring)

private theorem w379079 (E L : Type) [Field E] [Field L] [Algebra E L] (t : L)
    (ht : Transcendental E t) :
    w677221 E L t ht ⟨t, Algebra.self_mem_adjoin_singleton E t⟩ = 1 := by
  change algEquivOfTranscendental E t ht
    (derivative ((algEquivOfTranscendental E t ht).symm ⟨t, _⟩)) = 1
  simp

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem w168639 (E L : Type) [Field E] [Field L] [Algebra E L] (t : L)
    (ht : Transcendental E t) :
    KaehlerDifferential.D E (IntermediateField.adjoin E {t})
      ⟨t, IntermediateField.mem_adjoin_simple_self E t⟩ ≠ 0 := by
  intro h
  have h0 : KaehlerDifferential.map E E (Algebra.adjoin E {t}) (IntermediateField.adjoin E {t})
      (KaehlerDifferential.D E _ ⟨t, Algebra.self_mem_adjoin_singleton E t⟩) = 0 := by
    rw [KaehlerDifferential.map_D]
    exact h
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors (Algebra.adjoin E {t}))
    (KaehlerDifferential.map E E (Algebra.adjoin E {t}) (IntermediateField.adjoin E {t}))).mp h0
  rw [Submonoid.smul_def] at hs
  have := congrArg (w677221 E L t ht).liftKaehlerDifferential hs
  rw [map_smul, map_zero, Derivation.liftKaehlerDifferential_comp_D, w379079,
    smul_eq_mul, mul_one] at this
  exact nonZeroDivisors.coe_ne_zero s this

end w439130.w733592.w406535
