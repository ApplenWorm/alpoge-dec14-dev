module

public import P.M30052
import P.M88634

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w904492
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem w209440.w576415 (P : w209440 p M) (j : OnePoint (ZMod p)) : w327685 (P.H j) ((p + 1) * P.c.R) :=
  w776451.w576415 P j
theorem w209440.w488468 (P : w209440 p M) : w327685 P.v821188 ((p ^ 2 + 3 * p + 1) * P.c.R) :=
  ((w776451.w093978 P).box (P.c.w318804.smul p)).mono (le_of_eq (by ring))
theorem w209440.w784086 (P : w209440 p M) (n : ℕ) : w322504.w553964 (P.E (n + 1)) ≤ w322504.w553964 (P.E n) +
    ∑ i ∈ Finset.range (n + 2), w322504.w553964 (P.v821188.step ((p ^ 2 + p + 1) * P.c.R - i)) :=
  (w776451.w264201 P (n + 1)).trans (add_le_add (w776451.w218323 P) le_rfl)
theorem w209440.v645221 (P : w209440 p M) : ∀ᶠ n : ℕ in atTop, w322504.w553964 (P.E n) ≤
    ((n + 2).choose 2 : ℕ) * M.v296260 - (n + 1) * w418327 P.v821188 ((p ^ 2 + p + 1) * P.c.R) +
      w287016 P.v821188 ((p ^ 2 + p + 1) * P.c.R) := by
  have sum : ∀ n, w322504.w553964 (P.E n) ≤ ∑ d ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (d + 1),
      w322504.w553964 (P.v821188.step ((p ^ 2 + p + 1) * P.c.R - i)) := fun n => by
    induction n with
    | zero => simpa [w776451.w162894, w322504.w629957] using w776451.w264201 P 0
    | succ n ih => exact ((P.w784086 n).trans (add_le_add ih le_rfl)).trans_eq (Finset.sum_range_succ _ _).symm
  filter_upwards [eventually_ge_atTop (2 * ((p ^ 2 + 3 * p + 1) * P.c.R))] with n hn
  exact (sum n).trans (w904492.w776451.w329158 P.w488468 (s := 2 * p * P.c.R) (by push_cast; ring) hn)
end w357961.w080701
