import P.M56677
import P.M31569

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

open w083442 in
theorem w923327 : w930169 := by
  intro sh w093127 fl n X _ U hU
  obtain ⟨hQ, w633072, w963259, hchar⟩ := w093127 n X U hU
  exact ⟨hQ, w633072, w963259, hchar, fun f hf h => w792925 fl hU hf h, w656248, w171216,
    fun B B' => w686112, fun φ hφ => ⟨w583306 sh hU hφ, w568760 fl hU hφ⟩⟩

end w439130.w705092.v776857
