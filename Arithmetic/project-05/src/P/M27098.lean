module
public import P.M81656

public section

namespace w439130.w409989

open w351061

namespace w760194

private theorem w261922 (p e : ℕ) (he : 1 ≤ e) :
    (if 2 ≤ e then p ^ e else 1) * p ^ 2 ≤ (p ^ e) ^ 2 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · split_ifs <;> simp [Nat.zero_pow (by omega : 0 < e)]
  split_ifs with h2
  · rw [← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right hp (by omega)
  · obtain rfl : e = 1 := by omega
    simp

private theorem w350564 (m : ℕ) :
    w769405 m = ∏ p ∈ m.primeFactors,
      (if 2 ≤ m.factorization p then p ^ m.factorization p else 1) := by
  rw [w769405, Finset.prod_filter]

end w760194

open w760194 in
theorem w894383 : w760194 := by
  intro m hm
  have w728137 : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m :=
    Nat.prod_factorization_pow_eq_self hm.ne'
  calc w769405 m * w856042 m ^ 2
      = ∏ p ∈ m.primeFactors,
          (if 2 ≤ m.factorization p then p ^ m.factorization p else 1) * p ^ 2 := by
        rw [w350564, w856042, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    _ ≤ ∏ p ∈ m.primeFactors, (p ^ m.factorization p) ^ 2 := by
        refine Finset.prod_le_prod fun p hp => w261922 p _ ?_
        exact (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hm.ne'
          (Nat.dvd_of_mem_primeFactors hp))
    _ = m ^ 2 := by rw [Finset.prod_pow, w728137]

end w439130.w409989
