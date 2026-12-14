module
public import P.M41613
import P.M17209
import P.M29614

@[expose] public section

noncomputable section
namespace w439130.w534333
open MvPolynomial w439130.V w439130.V.w618655

namespace w991617

theorem w929589 {K : Type} [Field K] [CharZero K] {n : ℕ} (t : Fin n → K)
    (ht : IsTranscendenceBasis ℚ t) (y : K) : ∃ g, w854558 g t y := by
  have hQ : ¬ AlgebraicIndependent ℚ fun o : Option (Fin n) => o.elim y t := by
    rw [AlgebraicIndependent.option_iff]
    rintro ⟨-, w592256⟩
    exact w592256 (ht.isAlgebraic.isAlgebraic _)
  have w512847 : ¬ AlgebraicIndependent ℤ fun o : Option (Fin n) => o.elim y t := by
    intro h
    have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
    exact hQ (h.extendScalars ℚ)
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero] at w512847
  push Not at w512847
  obtain ⟨H, hH, w152520⟩ := w512847
  obtain ⟨g, hg⟩ := w056610.w794688.w387994 H
  exact ⟨g, H, w152520, hg, hH⟩

end w991617

theorem w820585 : w991617 := fun K _ _ _ z =>
  ⟨fun _ ⟨hz, _, _, _, w, hw, hgen⟩ => V.w052580.w552718.w950963 z w hz hw hgen,
    fun hz x => w991617.w929589 z hz x⟩

end w439130.w534333
