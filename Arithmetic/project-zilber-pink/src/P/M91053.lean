module
public import P.M90321
import P.M77932
import P.M43654

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w512688 (w : w178017 L) {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {n : ℕ}
    {V : Fin 2 → w131897 → 𝓞 L} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] (hR : w.w428852 ω S n V β q)
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    w.w620358 ω S G n V := by
  exact w467794.w549986 w hreg hR hn

theorem w537736 (w : w178017 L) {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {n : ℕ}
    {V : Fin 2 → w131897 → 𝓞 L} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] (hR : w.w428852 ω S n V β q)
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    w.w990484 ω S G n V β q := by
  exact w467794.w542618 w hreg hR hn

end w883580.Field.v690086
