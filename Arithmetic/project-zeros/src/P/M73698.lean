module

public import P.M45919

@[expose] public section

noncomputable section

namespace w920300.w403676.w978382.w842477

open Polynomial w920300.w403676.w978382

variable {k : ℕ} (node : Fin k → ℤ)

def w525304 (m : ℕ) (v : Fin k) (j i : ℕ) : ℤ :=
  (taylor (node v) (X ^ i * w607290 node ^ j)).coeff m

def v958648 (s p : ℕ) (v : Fin k) : ℤ :=
  (taylor (node v) (w607290 node ^ s)).coeff p

theorem w210367 (v : Fin k) : w607290 node = (X - C (node v)) * w391006 node v := by
  unfold w607290 w391006
  exact (Finset.mul_prod_erase Finset.univ (fun w => X - C (node w)) (Finset.mem_univ v)).symm

theorem w467869 (v : Fin k) (s : ℕ) :
    taylor (node v) (w607290 node ^ s) = X ^ s * taylor (node v) (w391006 node v) ^ s := by
  rw [taylor_pow, w210367 node v, taylor_mul, map_sub, taylor_X, taylor_C, add_sub_cancel_right,
    mul_pow]

theorem w915981 {m j : ℕ} (v : Fin k) (i : ℕ) (h : m < j) : w525304 node m v j i = 0 := by
  unfold w525304
  rw [taylor_mul, w467869, mul_left_comm, coeff_X_pow_mul', if_neg (by omega)]

theorem w966341 {s p : ℕ} (v : Fin k) (h : p < s) : v958648 node s p v = 0 := by
  unfold v958648
  rw [w467869, coeff_X_pow_mul', if_neg (by omega)]

theorem w811447 (v : Fin k) (s : ℕ) :
    v958648 node s s v = (∏ w ∈ Finset.univ.erase v, (node v - node w)) ^ s := by
  unfold v958648
  rw [w467869, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, ← taylor_pow,
    taylor_coeff_zero, eval_pow]
  congr 1
  simp [w391006, eval_prod]

theorem w672808 (hinj : Function.Injective node) (v : Fin k) (s : ℕ) :
    v958648 node s s v ≠ 0 := by
  rw [w811447]
  refine pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun w hw => sub_ne_zero.mpr fun h => ?_)
  exact (Finset.ne_of_mem_erase hw) (hinj h).symm

theorem w741419 (v : Fin k) (m j i s : ℕ) :
    w525304 node m v (j + s) i =
      ∑ p ∈ Finset.range (m + 1), v958648 node s p v * w525304 node (m - p) v j i := by
  unfold w525304 v958648
  rw [show (X ^ i * w607290 node ^ (j + s) : ℤ[X]) = w607290 node ^ s * (X ^ i * w607290 node ^ j) by ring,
    taylor_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem w154848 (v : Fin k) (m j i s : ℕ) :
    w525304 node (m + s) v (j + s) i =
      ∑ q ∈ Finset.range (m + 1), v958648 node s (s + q) v * w525304 node (m - q) v j i := by
  rw [w741419, show m + s + 1 = s + (m + 1) by omega, Finset.sum_range_add,
    Finset.sum_eq_zero (fun p hp => by rw [w966341 node v (Finset.mem_range.mp hp), zero_mul]),
    zero_add]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [show m + s - (s + q) = m - q by omega]

end w920300.w403676.w978382.w842477
