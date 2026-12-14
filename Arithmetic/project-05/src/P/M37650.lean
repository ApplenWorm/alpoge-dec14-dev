module
public import P.M18343

@[expose] public section

namespace w387988

theorem w500107 (k : ℕ) :
    Nat.factorial k / Nat.factorial (k / 2) ^ 2 ≤ (k + 1) * 2 ^ k := by
  set m := k / 2 with hm
  have w062960 : m ≤ k := Nat.div_le_self k 2
  have hfac : (k - m).factorial ≤ (k + 1) * m.factorial :=
    calc (k - m).factorial ≤ (m + 1).factorial := Nat.factorial_le (by omega)
      _ = (m + 1) * m.factorial := Nat.factorial_succ m
      _ ≤ (k + 1) * m.factorial := Nat.mul_le_mul_right _ (by omega)
  apply Nat.div_le_of_le_mul
  rw [← Nat.choose_mul_factorial_mul_factorial w062960]
  calc k.choose m * m.factorial * (k - m).factorial
      ≤ 2 ^ k * m.factorial * ((k + 1) * m.factorial) := by
        gcongr
        exact Nat.choose_le_two_pow k m
    _ = m.factorial ^ 2 * ((k + 1) * 2 ^ k) := by ring

theorem w951252 (k : ℕ) :
    2 ^ k ≤ 2 * (k + 1) * 2 ^ (Nat.factorial k).factorization 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set s := (Nat.digits 2 k).sum
  have w573381 : padicValNat 2 k.factorial = k - s := by
    simpa using sub_one_mul_padicValNat_factorial (p := 2) k
  have hsk : s ≤ k := Nat.digit_sum_le 2 k
  have hlen : s ≤ Nat.log 2 k + 1 := by
    rw [← Nat.length_digits 2 k (by norm_num) hk.ne']
    simpa using List.sum_le_length_nsmul (Nat.digits 2 k) 1
      fun x hx => Nat.lt_succ_iff.mp (Nat.digits_lt_base (by norm_num) hx)
  have w462571 : 2 ^ s ≤ 2 * k :=
    calc 2 ^ s ≤ 2 ^ (Nat.log 2 k + 1) := Nat.pow_le_pow_right (by norm_num) hlen
      _ = 2 * 2 ^ Nat.log 2 k := by ring
      _ ≤ 2 * k := Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hk.ne')
  rw [Nat.factorization_def _ Nat.prime_two, w573381]
  calc 2 ^ k = 2 ^ (k - s) * 2 ^ s := by rw [← pow_add, Nat.sub_add_cancel hsk]
    _ ≤ 2 ^ (k - s) * (2 * k) := Nat.mul_le_mul_left _ w462571
    _ = 2 * k * 2 ^ (k - s) := by ring
    _ ≤ 2 * (k + 1) * 2 ^ (k - s) := by gcongr; omega

end w387988
