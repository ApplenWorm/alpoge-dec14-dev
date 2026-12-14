module

public import P.M89365
public import Mathlib.RingTheory.WittVector.TeichmullerSeries
public import P.M21443
public import P.M22305

@[expose] public section

noncomputable section
namespace w920300.w296662.w565755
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

end w920300.w296662.w565755
