module
public import P.M18343

@[expose] public section

namespace w387988

private theorem w830342 {n : ℕ} (d : ℕ) (hn : 0 < n) :
    ∀ k : ℕ, d ^ k * Nat.factorial k ≤ w674551 n d (k + 1)
  | 0 => by simp [w674551]; omega
  | k + 1 => by
    have ih := w830342 d hn k
    have w424931 : (k + 1) * d ≤ n + (k + 1) * d := Nat.le_add_left _ _
    calc d ^ (k + 1) * Nat.factorial (k + 1) = (d ^ k * Nat.factorial k) * ((k + 1) * d) := by
          rw [pow_succ, Nat.factorial_succ]; ring
      _ ≤ w674551 n d (k + 1) * (n + (k + 1) * d) := Nat.mul_le_mul ih w424931
      _ = w674551 n d (k + 1 + 1) := by
          rw [w674551, w674551, Finset.prod_range_succ _ (k + 1)]

private theorem w787200 (k : ℕ) :
    Nat.factorial k * Nat.centralBinom k = ∏ i ∈ Finset.range k, (k + 1 + i) := by
  rw [← Nat.ascFactorial_eq_prod_range]
  have h1 : Nat.factorial k * (k + 1).ascFactorial k = Nat.factorial (2 * k) := by
    rw [Nat.factorial_mul_ascFactorial, two_mul]
  have h2 : Nat.centralBinom k * Nat.factorial k * Nat.factorial k = Nat.factorial (2 * k) := by
    have := Nat.choose_mul_factorial_mul_factorial (n := 2 * k) (k := k) (by omega)
    rwa [show 2 * k - k = k by omega, ← Nat.centralBinom_eq_two_mul_choose] at this
  have hpos : 0 < Nat.factorial k := Nat.factorial_pos k
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [h1, ← h2]
  ring

theorem w512324 {n : ℕ} (d k : ℕ) (hn : 0 < n) :
    d ^ (k - 1) * Nat.factorial (k - 1) ≤ w674551 n d k := by
  cases k with
  | zero => simp [w674551]
  | succ k => simpa using w830342 d hn k

theorem w522018 {n k : ℕ} (w999132 : k < n) :
    Nat.factorial k * Nat.centralBinom k ≤ w674551 n 1 k := by
  rw [w787200, w674551]
  exact Finset.prod_le_prod fun i _ => by omega

end w387988
