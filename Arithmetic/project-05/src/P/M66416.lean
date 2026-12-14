module
public import P.M29757

@[expose] public section

namespace w387988

open w351061

private lemma w688113 (m : ℕ) : 0 < w856042 m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma w899986 (m n : ℕ) : w856042 (m * n) ≤ w856042 m * w856042 n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simpa [w856042] using Nat.one_le_iff_ne_zero.2 (w688113 n).ne'
  rcases eq_or_ne n 0 with rfl | hn
  · simpa [w856042] using Nat.one_le_iff_ne_zero.2 (w688113 m).ne'
  classical
  rw [w856042, Nat.primeFactors_mul hm hn, w856042, w856042, ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos)

private lemma w091030 (m : ℕ) (hm : 0 < m) : w856042 m ≤ m :=
  Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

private lemma w769985 (m n : ℕ) (h : m ∣ n) (hn : n ≠ 0) : w856042 m ≤ w856042 n :=
  Finset.prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono h hn)
    fun _ hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le

theorem w371999 : w443720 :=
  ⟨w899986, fun m _ hk => by rw [w856042, Nat.primeFactors_pow m hk.ne', w856042], w091030,
    w769985⟩

end w387988
