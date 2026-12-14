import P.M48322
import Mathlib.RingTheory.WittVector.TeichmullerSeries

noncomputable section
namespace w439130.w906888.w565755
open w357961.w560388
open w357961.w080701 (w702044)

theorem w320743 : w327954 := by
  intro p _ n x
  cases n with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ n =>
    have h := WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff x n
    refine ⟨fun i => ((_root_.frobeniusEquiv _ p).symm ^ i) (x.coeff i), ?_⟩
    convert h using 3
    · ext; simp
    · exact mul_comm _ _

end w439130.w906888.w565755
