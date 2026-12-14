module
public import P.M76094

@[expose] public section

namespace w357961.v810778.v795747

def w938593 (x n : ℕ) : Prop := x ≤ 2 ^ n
def w856118 (x n : ℕ) : Prop := 2 ^ n ≤ x
def w284317 (x n : ℕ) : Prop := x = 2 ^ n

variable {x y n m : ℕ}

theorem w284317.up (h : w284317 x n) : w938593 x n := by
  exact h.le
theorem w284317.lo (h : w284317 x n) : w856118 x n := by
  exact h.ge

theorem w741303 (hx : w938593 x n) (hy : w856118 y m) (h : n ≤ m) : x ≤ y := by
  exact hx.trans ((Nat.pow_le_pow_right two_pos h).trans hy)
theorem w840543 (hx : w938593 x n) (hy : w856118 y m) (h : n < m) : x < y := by
  exact hx.trans_lt ((Nat.pow_lt_pow_right one_lt_two h).trans_le hy)
theorem w938593.mono (hx : w938593 x n) (h : n ≤ m) : w938593 x m := by
  exact hx.trans (Nat.pow_le_pow_right two_pos h)
theorem w856118.mono (hx : w856118 x n) (h : m ≤ n) : w856118 x m := by
  exact (Nat.pow_le_pow_right two_pos h).trans hx
theorem w938593.v558824 (hy : w938593 y n) (h : x ≤ y) : w938593 x n := by
  exact h.trans hy
theorem w856118.v558824 (hx : w856118 x n) (h : x ≤ y) : w856118 y n := by
  exact hx.trans h

theorem w938593.v665726 : w938593 0 0 := by
  exact Nat.zero_le _
theorem w938593.v122109 : w938593 1 0 := by
  exact le_rfl
theorem w938593.v224196 : w938593 2 1 := by
  exact le_rfl
theorem w938593.v458496 (n : ℕ) : w938593 (OfNat.ofNat n) (OfNat.ofNat n) := by
  exact (Nat.lt_two_pow_self).le
theorem w938593.w476123 (n : ℕ) : w938593 (2 ^ n) n := by
  exact le_rfl
theorem w938593.add (hx : w938593 x n) (hy : w938593 y m) : w938593 (x + y) (max n m + 1) := by
  have h1 := hx.mono (le_max_left n m)
  have h2 := hy.mono (le_max_right n m)
  unfold w938593 at *
  rw [pow_succ]
  omega
theorem w938593.mul (hx : w938593 x n) (hy : w938593 y m) : w938593 (x * y) (n + m) := by
  rw [w938593, pow_add]
  exact Nat.mul_le_mul hx hy
theorem w938593.pow (hx : w938593 x n) (k : ℕ) : w938593 (x ^ k) (k * n) := by
  rw [w938593, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left hx k
theorem w938593.v964276 (hx : w938593 x n) (hy : w856118 y m) : w938593 (x / y) (n - m) := by
  rcases Nat.eq_zero_or_pos y with rfl | hy0
  · simp [w938593]
  refine Nat.div_le_of_le_mul (hx.trans ?_)
  calc 2 ^ n ≤ 2 ^ (m + (n - m)) := Nat.pow_le_pow_right two_pos (by omega)
    _ = 2 ^ m * 2 ^ (n - m) := pow_add _ _ _
    _ ≤ y * 2 ^ (n - m) := Nat.mul_le_mul_right _ hy
theorem w938593.w115411 (hx : w938593 x n) : Nat.log 2 x ≤ n := by
  calc Nat.log 2 x ≤ Nat.log 2 (2 ^ n) := Nat.log_mono_right hx
    _ = n := Nat.log_pow one_lt_two n
theorem w938593.w553964 (hx : w938593 x n) (hn : w938593 (n + 1) m) : w938593 (w553964 x) (3 * m) := by
  have h : Nat.log 2 x + 1 ≤ 2 ^ m := (Nat.succ_le_succ hx.w115411).trans hn
  rw [w938593, w357961.v810778.w553964, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left h 3

theorem w856118.v938818 (h : 1 ≤ x) : w856118 x 0 := by
  exact h
theorem w856118.v585129 (h : w856118 x n) : 1 ≤ x := by
  exact (Nat.one_le_two_pow).trans h
theorem w856118.w476123 (n : ℕ) : w856118 (2 ^ n) n := by
  exact le_rfl
theorem w856118.mul (hx : w856118 x n) (hy : w856118 y m) : w856118 (x * y) (n + m) := by
  rw [w856118, pow_add]
  exact Nat.mul_le_mul hx hy
theorem w856118.pow (hx : w856118 x n) (k : ℕ) : w856118 (x ^ k) (k * n) := by
  rw [w856118, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left hx k
theorem w856118.v964276 (hx : w856118 x n) (hy : w938593 y m) (h0 : 0 < y) (h : m ≤ n) : w856118 (x / y) (n - m) := by
  rw [w856118, Nat.le_div_iff_mul_le h0]
  calc 2 ^ (n - m) * y ≤ 2 ^ (n - m) * 2 ^ m := Nat.mul_le_mul_left _ hy
    _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel h]
    _ ≤ x := hx
theorem w856118.w553964 (x : ℕ) : w856118 (w553964 x) 0 := by
  exact Nat.one_le_pow _ _ (Nat.succ_pos _)

theorem v374060 (a b c : ℕ) : max a b + c = max (a + c) (b + c) := by
  omega
theorem v131860 (a b c : ℕ) : c + max a b = max (c + a) (c + b) := by
  omega
theorem v394163 (a b c : ℕ) : c * max a b = max (c * a) (c * b) := by
  exact Nat.mul_max_mul_left c a b |>.symm

macro "w606267" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply w284317.up; assumption) | exact w938593.v665726 | exact w938593.v122109 | exact w938593.v224196 | exact w938593.v458496 _
  | apply w938593.add | apply w938593.mul | exact w938593.w476123 _ | apply w938593.pow | (apply w938593.v964276; on_goal 2 => assumption))
macro "w864160" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply w284317.lo; assumption) | apply w856118.mul | exact w856118.w476123 _ | apply w856118.pow)

end w357961.v810778.v795747
