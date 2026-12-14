module
public import P.M29757

public section

namespace w387988

private theorem w624936 (n : ℕ) :
    (Nat.fib (n + 1) : ℤ) ^ 2 - Nat.fib (n + 1) * Nat.fib n - (Nat.fib n : ℤ) ^ 2 = (-1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.fib_add_two, pow_succ]
    push_cast
    linear_combination -ih

theorem w540019 : w801756 := fun n => by
  linear_combination 4 * w624936 n

end w387988
