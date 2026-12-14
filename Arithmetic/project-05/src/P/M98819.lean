module
public import P.M73343

@[expose] public section

namespace w439130.w409989

open w351061 w387988

namespace w824480

theorem w902567 {g n : ℕ} (hn : n ≠ 0) (hg : g ∣ n) (hgn : g < n) :
    ∃ l ∈ n.primeFactors, g ∣ n / l := by
  obtain ⟨k, rfl⟩ := hg
  have w578897 : k ≠ 1 := by
    rintro rfl
    simp at hgn
  obtain ⟨l, hl, j, rfl⟩ := Nat.exists_prime_and_dvd w578897
  refine ⟨l, Nat.mem_primeFactors.2 ⟨hl, ⟨g * j, by ring⟩, hn⟩, ?_⟩
  rw [mul_left_comm, Nat.mul_div_cancel_left _ hl.pos]
  exact dvd_mul_right _ _

theorem w167347 {p m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (w527694 : p ∣ Nat.fib m) (hpn : p ∣ Nat.fib n) :
    ∃ l ∈ n.primeFactors, p ∣ Nat.fib (n / l) := by
  have hpg : p ∣ Nat.fib (Nat.gcd m n) := by
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd w527694 hpn
  have hgn : Nat.gcd m n < n := lt_of_le_of_lt (Nat.gcd_le_left n (by omega)) hmn
  obtain ⟨l, hl, hgl⟩ :=
    w902567 (by omega) (Nat.gcd_dvd_right m n) hgn
  exact ⟨l, hl, hpg.trans (Nat.fib_dvd _ _ hgl)⟩

end w824480

open w824480 in
theorem w351049 : w824480 := by
  intro n hn h
  have hpos : ∀ l ∈ n.primeFactors, 0 < Nat.fib (n / l) := fun l hl =>
    Nat.fib_pos.2 (Nat.div_pos (Nat.le_of_mem_primeFactors hl) (Nat.pos_of_mem_primeFactors hl))
  refine Nat.le_of_dvd (Finset.prod_pos hpos) (Finset.prod_primes_dvd _
    (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).prime) fun p hp => ?_)
  obtain ⟨hp, hp1⟩ := Finset.mem_filter.1 hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have hsq : ¬ p ^ 2 ∣ Nat.fib n := by
    rw [hpp.pow_dvd_iff_le_factorization (Nat.mem_primeFactors.1 hp).2.2, hp1]
    omega
  obtain ⟨m, hm1, hmn, w527694⟩ : ∃ m, 1 ≤ m ∧ m < n ∧ p ∣ Nat.fib m := by
    by_contra! hc
    exact h p ⟨hpp, hdvd, hsq, hc⟩
  obtain ⟨l, hl, w618899⟩ := w167347 hm1 hmn w527694 hdvd
  exact w618899.trans (Finset.dvd_prod_of_mem _ hl)

end w439130.w409989
