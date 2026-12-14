import P.M71003

open MeasureTheory
open scoped NNReal
noncomputable section
namespace w439130.w906888.v602443
open w357961 w439130.w906888.w682013

namespace w062100

theorem w887858 (A : v166225) (T : A.M.Sub Unit) (x : ℝ≥0) :
    A.D (x • w560912.v777704 T) = -(x * A.v957260 T) := by
  have h := A.w179796 x 0 (w560912.v777704 T)
  rw [w560912.w352774, A.w086212] at h
  rw [h, mul_neg]

theorem w259705 (A : v166225) (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) (h0 : (A.v132842 q).w907786 n = 0) :
    (A.v132842 q).b (w560912.v777704 T) n = A.B.w689796 q T n := by
  rw [(A.v132842 q).w832949 _ (w925553.w647524 T) n h0]
  have htop : (A.v132842 q).T.w605439 ((A.v132842 q).w199037 ⊤) n.pt.1 = 0 := by
    have h := (A.v132842 q).T.w034898 (ι := Unit) n.pt.2
    rw [v747052.Sub.w972527] at h
    rw [(A.v132842 q).w557385, h, show (A.v132842 q).T.tow738040.w907786 n.pt.1 = 0 from h0, mul_zero]
  have hbot : (A.v132842 q).T.w605439 ((A.v132842 q).w199037 ⊥) n.pt.1 = 0 := by
    rw [(A.v132842 q).w422231]
    exact (A.v132842 q).T.w753899 n.pt.2
  have e : (fun β => (A.v132842 q).T.w605439 ((A.v132842 q).w199037 ((w560912.v777704 T).step β)) n.pt.1) =
      (Set.Ioc 0 1).indicator fun _ => (A.v132842 q).T.w605439 ((A.v132842 q).w199037 T) n.pt.1 := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [w560912.w810909 T h₀, htop, Set.indicator_of_notMem fun h => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [w560912.w429276 T h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [w560912.w768250 T h₁, hbot, Set.indicator_of_notMem fun h => h.2.not_gt h₁]
  rw [e, integral_indicator_const _ measurableSet_Ioc]
  simp [w585747.w689796, A.B.w922226]

end w062100

theorem w744143 : w062100 := by
  intro A q n T x h0
  have hb := (A.v132842 q).w110835 x 0 (w560912.v777704 T) n
  rw [w560912.w352774] at hb
  rw [v166225.w781854, v166225.w389865, w062100.w887858, hb, w062100.w259705 A q n T h0]
  ring

end w439130.w906888.v602443
