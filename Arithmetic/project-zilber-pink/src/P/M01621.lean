module
public import P.M54562
import P.M63701

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace v622112
variable {A : v746865} (d : v622112 A)

theorem w835270 : ∀ᶠ C in atTop, d.w666657 C := by
  obtain ⟨C₀, w868153, h₀⟩ := (d.w606018.and (eventually_ge_atTop (0 : ℝ))).exists
  filter_upwards [eventually_ge_atTop (16 * C₀ + 416)] with C hC k E p hp
  exact ⟨v746865.w696187 E.tov999155 E.fin (w272062.v141600 ℚ hp),
    w272062.w694178 d E h₀ w868153 hC hp⟩

end v622112
end w357961
