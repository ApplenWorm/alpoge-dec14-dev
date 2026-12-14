import Mathlib

section

namespace w403962.v608917

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

theorem w473124 (n : ℤ) (h : ¬ (p : ℤ) ∣ n) : IsUnit (n : WittVector p K) := by
  refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
  rw [← WittVector.constantCoeff_apply, map_intCast]
  exact fun h0 => h ((CharP.intCast_eq_zero_iff K p n).1 h0)

theorem v398430 : CharZero (WittVector p K) := by
  refine charZero_of_inj_zero fun n hn => ?_
  by_contra h0
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 p (Fact.out : p.Prime).ne_one
  have w952903 : IsUnit (m : WittVector p K) :=
    mod_cast w473124 p K m (mod_cast hm)
  push_cast at hn
  rw [w952903.mul_left_eq_zero] at hn
  exact WittVector.p_nonzero p K (pow_eq_zero_iff'.1 hn).1

end w403962.v608917
