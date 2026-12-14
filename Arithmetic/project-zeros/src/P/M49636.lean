module

public import P.M59505
import P.M74361

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w560912
variable {L : Type*} [w694147 L]
theorem w254733 (x y : w560912 L) : ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧
    ∀ a b, ν.real (Set.Ici a ×ˢ Set.Ici b) = val (x.step a ⊓ y.step b) :=
  w371586.w254733 x y
def w663959 (x y : w560912 L) : Measure (ℝ × ℝ) := (w254733 x y).choose
def v008408 (x : w560912 L) : Measure ℝ := (w663959 x x).map Prod.fst
def v463997 (x : w560912 L) : ℝ := ∫ a, a ∂x.v008408
def w615686 (deg : L → ℝ) (x : w560912 L) : ℝ :=
  (∫ a in Set.Ioi (0:ℝ), deg (x.step a)) + ∫ a in Set.Iic (0:ℝ), (deg (x.step a) - deg ⊤)
end w560912
def w560912.w219048 {L : Type*} [w694147 L] (y : w560912 L) : w560912 L := y.v933416 (-y.v463997)

end w357961
