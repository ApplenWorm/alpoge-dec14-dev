module
public import P.M33931

@[expose] public section

namespace w387988

open w351061

theorem w096478 {n m : ℕ} (hm : m ≤ n) :
    padicValNat 2 (n.descFactorial m) ≤ m + Nat.log 2 n := by
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    padicValNat.mul (Nat.factorial_ne_zero _) (Nat.choose_pos hm).ne']
  have h1 := sub_one_mul_padicValNat_factorial (p := 2) m
  have h2 := Nat.factorization_choose_le_log (p := 2) (n := n) (k := m)
  rw [Nat.factorization_def _ Nat.prime_two] at h2
  norm_num at h1
  omega

private theorem w758591 (a : ℕ) : (Nat.digits 2 a).sum ≤ Nat.log 2 a + 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rw [← Nat.length_digits 2 a (by norm_num) ha.ne']
  have h : ∀ d ∈ Nat.digits 2 a, d ≤ 1 := fun d hd =>
    Nat.le_of_lt_succ (Nat.digits_lt_base (by norm_num) hd)
  simpa using List.sum_le_length_nsmul _ 1 h

theorem w326297 (a : ℕ) : a ≤ padicValNat 2 a.factorial + Nat.log 2 a + 1 := by
  have h1 := sub_one_mul_padicValNat_factorial (p := 2) a
  have h2 := w758591 a
  norm_num at h1
  omega

end w387988
