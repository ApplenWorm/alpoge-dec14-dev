import Mathlib
import P.M33870
import P.M20871

namespace v648205.w538264

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem w845481 (K : Type) [Field K] [NumberField K] {n : ℕ} (hn : 3 ≤ n) :
    ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (_ : Algebra K K') (_ : IsGalois K K'),
      (∀ a b : Gal(K'/K), a * b = b * a) ∧ (∀ w : InfinitePlace K', w.IsComplex) ∧
      ∃ ζ : K', IsPrimitiveRoot ζ n := by
  have : NeZero n := ⟨by omega⟩
  have hζ := IsCyclotomicExtension.zeta_spec n K (CyclotomicField n K)
  refine ⟨CyclotomicField n K, inferInstance, inferInstance, inferInstance,
    IsCyclotomicExtension.isGalois {n} K (CyclotomicField n K), ?_, ?_, ⟨_, hζ⟩⟩
  · intro a b
    apply hζ.autToPow_injective K
    rw [map_mul, map_mul, mul_comm]
  · have h0 : nrRealPlaces (CyclotomicField n K) = 0 := hζ.nrRealPlaces_eq_zero_of_two_lt (by omega)
    have hT : IsTotallyComplex (CyclotomicField n K) := nrRealPlaces_eq_zero_iff.mp h0
    exact hT.isComplex

end

end v648205.w538264
