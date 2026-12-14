import P.M21912
import P.M35938

open scoped NNReal
noncomputable section
namespace w439130.w906888.v602443
open w357961 w903466 w439130.w906888.w682013

namespace w849715

theorem w384365 (A : v166225) (q : Nat.Primes) (n : A.X q) : (A.v132842 q).b 0 n = 0 := by
  have h := (A.v132842 q).w110835 0 0 (0 : A.M.F) n
  rwa [w560912.w352774, w903466.zero_smul', NNReal.coe_zero, zero_mul] at h

theorem w327455 (A : v166225) (q : Nat.Primes) (n n' : A.X q) (T : A.M.Sub Unit) :
    |A.w389865 q n T - A.w389865 q n' T| ≤ Real.log q * dist n n' := by
  have w463900 : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h := v556251.w286355.w018650 (T := (A.v132842 q).T) (A.B.w087250 q T).1 n n'
  rw [v166225.w389865, v166225.w389865, show A.v957260 T + Real.log q * A.B.w689796 q T
      n - (A.v957260 T + Real.log q * A.B.w689796 q T n') =
      Real.log q * (A.B.w689796 q T n - A.B.w689796 q T n') by ring, abs_mul, abs_of_nonneg w463900]
  exact mul_le_mul_of_nonneg_left h w463900

theorem w248124 (A : v166225) (q : Nat.Primes) (n n' : A.X q) (hn : (A.v132842 q).w907786 n = 0)
    (hn' : (A.v132842 q).w907786 n' = 0) (y : A.M.F) :
    |A.w781854 q n y - A.w781854 q n' y| ≤ Real.log q * (w225675 y.w219048 * dist n n') := by
  have w463900 : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h := ((A.v132842 q).w453492 y 0).2.2.2.2 n n' hn hn'
  rw [w384365, w384365, sub_zero, sub_zero, w560912.w598705] at h
  rw [v166225.w781854, v166225.w781854, show A.D y - Real.log q *
      (A.v132842 q).b y n - (A.D y - Real.log q * (A.v132842 q).b y n') =
      -(Real.log q * ((A.v132842 q).b y n - (A.v132842 q).b y n')) by
        ring, abs_neg, abs_mul, abs_of_nonneg w463900]
  exact mul_le_mul_of_nonneg_left h w463900

theorem w962100 (A : v166225) (q : Nat.Primes) (n : A.X q) (hn : (A.v132842 q).w907786 n = 0)
    (S T : A.M.Sub Unit) :
    |A.B.w689796 q S n - A.B.w689796 q T n| ≤ √(w919496.v560712 S T) * dist n v887503.o := by
  have h := ((A.v132842 q).w453492 (w560912.v777704 S) (w560912.v777704 T)).2.2.2.2 n v887503.o hn (A.v132842 q).w464316
  rw [(A.v132842 q).w206923, (A.v132842 q).w206923, sub_zero, sub_zero, w062100.w259705 A q n S hn,
    w062100.w259705 A q n T hn] at h
  have hc : dist (w560912.v777704 S).w219048 (w560912.v777704 T).w219048 ≤ √(w919496.v560712 S T) := by
    refine (w560912.w473092 (A.v132842 q).w136977 _ _).trans_eq ?_
    rw [← w560912.w403311, Real.sqrt_sq dist_nonneg]
  exact h.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)

end w849715

theorem w927339 : w849715 := fun A q n n' hn hn' =>
  ⟨w849715.w327455 A q n n', w849715.w248124 A q n n' hn hn',
      w849715.w962100 A q n hn⟩

end w439130.w906888.v602443
