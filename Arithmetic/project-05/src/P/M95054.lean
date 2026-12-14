module
public import P.M18343

@[expose] public section

namespace w387988

open w351061

theorem w464920 {K m : ℕ} (hm : 0 < m)
    (h : ∀ p, p.Prime → K ≤ p → p ∣ m → p ^ 2 ∣ m) : w856042 m ^ 2 ≤ w954506 K m * m := by
  classical
  have hdvd : ∏ p ∈ m.primeFactors, (if p < K then p else p ^ 2) ∣ m := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm.ne']
    rw [Nat.prod_factorization_eq_prod_primeFactors]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have w527694 := Nat.dvd_of_mem_primeFactors hp
    split_ifs with hK
    · exact dvd_pow_self p (hpp.factorization_pos_of_dvd hm.ne' w527694).ne'
    · exact pow_dvd_pow p ((hpp.pow_dvd_iff_le_factorization hm.ne').1 (h p hpp (not_lt.1 hK) w527694))
  have hsplit : ∏ p ∈ m.primeFactors, (if p < K then p else p ^ 2) =
      w954506 K m * ∏ p ∈ m.primeFactors.filter (fun p => ¬ p < K), p ^ 2 := by
    rw [← Finset.prod_filter_mul_prod_filter_not m.primeFactors (· < K), w954506]
    congr 1
    · exact Finset.prod_congr rfl fun p hp => ite_eq_left (Finset.mem_filter.1 hp).2
    · exact Finset.prod_congr rfl fun p hp => ite_eq_right (Finset.mem_filter.1 hp).2
  have w062432 : w856042 m ^ 2 = w954506 K m ^ 2 * ∏ p ∈ m.primeFactors.filter (fun p => ¬ p < K), p ^ 2 := by
    rw [w856042, ← Finset.prod_filter_mul_prod_filter_not m.primeFactors (· < K), mul_pow, w954506,
      Finset.prod_pow]
  calc w856042 m ^ 2 = w954506 K m * ∏ p ∈ m.primeFactors, (if p < K then p else p ^ 2) := by
        rw [w062432, hsplit]; ring
    _ ≤ w954506 K m * m := Nat.mul_le_mul_left _ (Nat.le_of_dvd hm hdvd)

end w387988
