module
public import P.M30052
import P.M62479

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w904492
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem w209440.v388482 (P : w209440 p M) : ∀ᶠ n : ℕ in atTop,
    ((n + 2).choose 2 : ℕ) * M.v296260 - (n + 1) * (w418327 P.c.z P.c.R + ∑ j, ∑ a, w418327 (P.z j a) P.c.R) -
      p * (w287016 P.c.z P.c.R + ∑ j, ∑ a, w287016 (P.z j a) P.c.R) +
      (∑ j, w287016 (P.w006783 j) ((p + 1) * P.c.R) + ∑ a, ∑ b, w287016 (P.w479898 a b) ((p + 1) * P.c.R)) ≤
    w322504.w553964 (P.E n) := by
  let z : w097391.v084879 p → M.F := fun l => l.elim P.c.z fun x => P.z x.1 x.2
  have hz : ∀ l, w327685 (z l) P.c.R := fun l => by
    cases l <;> first | exact P.c.int | exact P.int _ _
  filter_upwards [w097391.v388482 hz] with n hn
  refine (le_of_eq_of_le ?_ hn).trans_eq (congrArg _ ((iInf_option _).trans (congrArg _ iInf_prod)))
  rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine congrArg (_ + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_)
    (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_))
  all_goals refine congrArg₂ w287016 (congrArg (w674138 _ · _ _) (congrArg (w252820 p) ?_)) rfl
  all_goals exact funext fun t => by cases t <;> rfl
end w357961.w080701
