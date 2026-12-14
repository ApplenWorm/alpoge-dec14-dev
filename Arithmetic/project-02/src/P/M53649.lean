import P.M24921
import P.M95601

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

open w146692 in
theorem w735462 : w818975 := by
  intro sh w845128 de X _ C k β e σ r hC h
  exact ⟨fun f i hf => w789895 sh hC h hf i,
    fun f hf => ⟨w014690 sh hC h, w614112 sh hC h hf⟩,
    fun φ i hφ => w492448 sh hC h hφ i, fun φ i hφ => w655095 sh hC h hφ i,
    (de X C k β e σ r hC h).1, (de X C k β e σ r hC h).2, w845128 X C k β e σ r hC h⟩

end w439130.w705092.v776857
