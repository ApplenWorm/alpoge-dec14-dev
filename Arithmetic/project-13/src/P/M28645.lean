import P.M27980
import P.M64608

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.E.v307400
open w357961 w357961.v746865 w903466

theorem w523946 {A : v746865} (q : Nat.Primes) (T : A.M.Sub Unit) {n : A.X q}
    (hn : (A.pl q).w907786 n = 0) :
    (A.pl q).b (w560912.v777704 T) n = A.w689796 q T n := by
  have e : (fun a => A.w689796 q ((w560912.v777704 T).step a) n) = (Set.Ioc 0 1).indicator fun _ =>
      A.w689796 q T n := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [w560912.w810909 T h₀, w349116 q hn, Set.indicator_of_notMem fun h => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [w560912.w429276 T h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [w560912.w768250 T h₁, w740316 q n, Set.indicator_of_notMem fun h => h.2.not_gt h₁]
  have fin : (Set.range (w560912.v777704 T).step).Finite := by
    refine (Set.toFinite ({⊤, T, ⊥} : Set (A.M.Sub Unit))).subset ?_
    rintro _ ⟨a, rfl⟩
    rcases le_or_gt a 0 with h₀ | h₀
    · simp [w560912.w810909 T h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · simp [w560912.w429276 T h₀ h₁]
    · simp [w560912.w768250 T h₁]
  rw [w378804 q fin hn, e, integral_indicator_const _ measurableSet_Ioc]
  simp

theorem w384365 {A : v746865} (q : Nat.Primes) (n : A.X q) : (A.pl q).b 0 n = 0 := by
  have h := (A.pl q).w110835 0 0 (0 : A.M.F) n
  rwa [w560912.w352774, w903466.zero_smul', NNReal.coe_zero, zero_mul] at h

theorem w729345 : w074002 := by
  intro A d q n n' hn hn'
  have w463900 : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  refine ⟨fun T => ?_, fun y => ?_, fun S T => ?_, fun y hy => ?_, fun y w => ?_⟩
  · have h := v556251.w286355.w018650 (T := (A.pl q).T) (A.w087250 q T).1 n n'
    simp only [w389865, w689796]
    rw [show d.deg T + Real.log q * (A.pl q).T.w605439 (A.w199037 q T) n.pt.1 -
        (d.deg T + Real.log q * (A.pl q).T.w605439 (A.w199037 q T) n'.pt.1) =
        Real.log q * ((A.pl q).T.w605439 (A.w199037 q T) n.pt.1 - (A.pl q).T.w605439
            (A.w199037 q T) n'.pt.1) by ring,
      abs_mul, abs_of_nonneg w463900]
    exact mul_le_mul_of_nonneg_left h w463900
  · have h := ((A.pl q).w453492 y 0).2.2.2.2 n n' hn hn'
    rw [w384365, w384365, sub_zero, sub_zero, w560912.w598705] at h
    simp only [w781854]
    rw [show d.D y - Real.log q * (A.pl q).b y n - (d.D y - Real.log q * (A.pl q).b y n') =
        -(Real.log q * ((A.pl q).b y n - (A.pl q).b y n')) by
          ring, abs_neg, abs_mul, abs_of_nonneg w463900]
    exact mul_le_mul_of_nonneg_left h w463900
  · have h := ((A.pl q).w453492 (w560912.v777704 S) (w560912.v777704 T)).2.2.2.2 n v887503.o hn (A.pl q).w464316
    rw [(A.pl q).w206923, (A.pl q).w206923, sub_zero, sub_zero, w523946 q S hn,
        w523946 q T hn] at h
    have hc : dist (w560912.v777704 S).w219048 (w560912.v777704 T).w219048 ≤ √(w919496.v560712 S T) := by
      refine (w560912.w473092 (A.pl q).w136977 _ _).trans_eq ?_
      rw [← w560912.w403311, Real.sqrt_sq dist_nonneg]
    exact h.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)
  · have h₁ := d.w285291 hy
    have h₂ := (le_abs_self _).trans ((A.pl q).w459121 y n)
    have h₃ := mul_le_mul_of_nonneg_left h₂ w463900
    simp only [w781854]
    nlinarith
  · have h := mul_le_mul_of_nonneg_left ((A.pl q).w429547 y w).1 w463900
    simp only [w781854]
    linarith

theorem w434435 : w561525 := by
  intro A d q n hn
  have w463900 : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  refine ⟨fun T c => ?_, fun C y z R hC hR w971534 w001209 hy hz => ?_⟩
  · have hD := d.w179796 c 0 (w560912.v777704 T)
    have hb := (A.pl q).w110835 c 0 (w560912.v777704 T) n
    rw [w560912.w352774] at hD hb
    simp only [w781854, w389865, hD, hb, d.w086212, w523946 q T hn]
    ring
  · have hy' : w510657 y 1 R := w438137.2 hy
    have hz' : w510657 z 1 R := w438137.2 hz
    have box := hC y z 1 R one_pos (by exact_mod_cast hR) w971534 w001209 hy' hz'
    rw [div_one] at box
    have col := mul_le_mul_of_nonneg_left (d.w456809 one_pos w971534 w001209 hy' hz' q n hn) w463900
    have part := (d.w729384 one_pos w971534 w001209 hy' hz').sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (w643934 ℓ y z)
    rw [Finset.sum_singleton] at part
    simp only [v622112.w354763] at box
    simp only [mul_add, mul_sub] at col
    simp only [w781854]
    linarith

end w439130.E.v307400
