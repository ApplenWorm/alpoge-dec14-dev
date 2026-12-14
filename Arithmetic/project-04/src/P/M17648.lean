module
public import P.M26827
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section
namespace w439130.w843312

namespace w882770

theorem w992303 {k K : Type} [Field k] [Field K] [Algebra k K] {x : K}
    (hx : ∀ O : ValuationSubring K, w358831 k K O → x ∈ O) : IsIntegral k x := by
  by_contra hxR
  have hx' : x ∉ (integralClosure k K).toSubring := hxR
  obtain ⟨V, w410659, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hx'
  exact hxV (hx V fun c => w410659 (isIntegral_algebraMap (x := c)))

end w882770

theorem w084294 : w882770 := by
  intro k K _ _ _ hK x hx
  exact hK.closed x (w882770.w992303 hx).isAlgebraic

end w439130.w843312
