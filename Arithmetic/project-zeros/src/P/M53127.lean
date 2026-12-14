module
public import P.M14197
import P.M06791

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

theorem w512688 (w : w178017) {ω : v052466} {S G : ℝ} (hreg : w913560 ω S G) {n : ℕ} {V : Fin 2 → w131897 → ℤ}
    {q w357067 : ℕ} [NeZero q] (hR : w428852 ω S n V q w357067) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    w620358 w ω S G n V := by
  exact w467794.w549986 w hreg hR hn

theorem w537736 (w : w178017) {ω : v052466} {S G : ℝ} (hreg : w913560 ω S G) {n : ℕ} {V : Fin 2 → w131897 → ℤ}
    {q w357067 : ℕ} [NeZero q] (hR : w428852 ω S n V q w357067) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    w990484 w ω S G n V q := by
  exact w467794.w542618 w hreg hR hn

end w883580
