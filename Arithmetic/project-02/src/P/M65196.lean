module
public import Mathlib

@[expose] public section

namespace w387988.w607049

theorem w559362 {σ E : Type} [Field E] [CharZero E] (f : MvPowerSeries σ E)
    (hf : ∀ j, MvPowerSeries.pderiv j f = 0) :
    f = algebraMap E (MvPowerSeries σ E) (MvPowerSeries.constantCoeff f) := by
  rw [← MvPowerSeries.c_eq_algebraMap]
  refine MvPowerSeries.pderiv.ext (fun i => ?_) ?_
  · rw [hf i, MvPowerSeries.pderiv_C]
  · rw [MvPowerSeries.constantCoeff_C]

end w387988.w607049
