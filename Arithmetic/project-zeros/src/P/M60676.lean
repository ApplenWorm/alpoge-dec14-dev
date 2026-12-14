module
public import P.M58629
public import P.M00348
public import P.M26905
public import P.M89781

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w407366

open w883580 w357961 w357961.w080701 w903466

theorem w878390 (w : w883580.w178017) (y : w.A.M.F) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → dist y (w904492.w381057 R y) ≤ 2 := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (w080701.w805022 y) 1 one_pos
  refine ⟨N, fun R hR => ?_⟩
  have h1 := hN R hR
  have h2 := w565168.w273390 (w280452 w.A) R y
  rw [dist_comm] at h1
  linarith

end w920300.v307400.w407366
