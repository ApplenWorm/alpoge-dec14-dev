module

public import P.M76094

@[expose] public section

namespace w357961.v810778.v795747

def w938593 (x n : ℕ) : Prop := x ≤ 2 ^ n
def w856118 (x n : ℕ) : Prop := 2 ^ n ≤ x
def w284317 (x n : ℕ) : Prop := x = 2 ^ n

variable {x y n m : ℕ}

theorem w284317.up (h : w284317 x n) : w938593 x n := le_of_eq h
theorem w284317.lo (h : w284317 x n) : w856118 x n := ge_of_eq h

theorem w741303 (hx : w938593 x n) (hy : w856118 y m) (h : n ≤ m) : x ≤ y :=
  (hx.trans (Nat.pow_le_pow_right two_pos h)).trans hy
theorem w840543 (hx : w938593 x n) (hy : w856118 y m) (h : n < m) : x < y :=
  (Nat.lt_of_le_of_lt hx (Nat.pow_lt_pow_right one_lt_two h)).trans_le hy
theorem w938593.mono (hx : w938593 x n) (h : n ≤ m) : w938593 x m := hx.trans (Nat.pow_le_pow_right two_pos h)
theorem w856118.mono (hx : w856118 x n) (h : m ≤ n) : w856118 x m := (Nat.pow_le_pow_right two_pos h).trans hx
theorem w938593.v558824 (hy : w938593 y n) (h : x ≤ y) : w938593 x n := h.trans hy
theorem w856118.v558824 (hx : w856118 x n) (h : x ≤ y) : w856118 y n := hx.trans h

theorem w938593.v665726 : w938593 0 0 := Nat.zero_le _
theorem w938593.v122109 : w938593 1 0 := le_rfl
theorem w938593.v224196 : w938593 2 1 := le_rfl
theorem w938593.v458496 (n : ℕ) : w938593 (OfNat.ofNat n) (OfNat.ofNat n) := Nat.lt_two_pow_self.le
theorem w938593.w476123 (n : ℕ) : w938593 (2 ^ n) n := le_rfl
theorem w938593.add (hx : w938593 x n) (hy : w938593 y m) : w938593 (x + y) (max n m + 1) := by
  have := hx.mono (le_max_left n m)
  have := hy.mono (le_max_right n m)
  unfold w938593 at *
  omega
theorem w938593.mul (hx : w938593 x n) (hy : w938593 y m) : w938593 (x * y) (n + m) := (Nat.mul_le_mul hx hy).trans_eq (pow_add ..).symm
theorem w938593.pow (hx : w938593 x n) (k : ℕ) : w938593 (x ^ k) (k * n) :=
  (Nat.pow_le_pow_left hx k).trans_eq (pow_mul' ..).symm
theorem w938593.v964276 (hx : w938593 x n) (hy : w856118 y m) : w938593 (x / y) (n - m) := by
  refine Nat.div_le_of_le_mul (hx.trans ?_)
  calc 2 ^ n ≤ 2 ^ (m + (n - m)) := Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ y * 2 ^ (n - m) := by rw [pow_add]; exact Nat.mul_le_mul_right _ hy
theorem w938593.w115411 (hx : w938593 x n) : Nat.log 2 x ≤ n := (Nat.log_mono_right hx).trans_eq (Nat.log_pow one_lt_two n)
theorem w938593.w553964 (hx : w938593 x n) (hn : w938593 (n + 1) m) : w938593 (w553964 x) (3 * m) :=
  (hn.v558824 (Nat.succ_le_succ hx.w115411)).pow 3

theorem w856118.v938818 (h : 1 ≤ x) : w856118 x 0 := h
theorem w856118.v585129 (h : w856118 x n) : 1 ≤ x := (Nat.two_pow_pos n).trans_le h
theorem w856118.w476123 (n : ℕ) : w856118 (2 ^ n) n := le_rfl
theorem w856118.mul (hx : w856118 x n) (hy : w856118 y m) : w856118 (x * y) (n + m) := (pow_add ..).trans_le (Nat.mul_le_mul hx hy)
theorem w856118.pow (hx : w856118 x n) (k : ℕ) : w856118 (x ^ k) (k * n) :=
  (pow_mul' ..).trans_le (Nat.pow_le_pow_left hx k)
theorem w856118.v964276 (hx : w856118 x n) (hy : w938593 y m) (h0 : 0 < y) (h : m ≤ n) : w856118 (x / y) (n - m) := by
  refine (Nat.le_div_iff_mul_le h0).2 (le_trans ?_ hx)
  calc 2 ^ (n - m) * y ≤ 2 ^ (n - m) * 2 ^ m := Nat.mul_le_mul_left _ hy
    _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel h]
theorem w856118.w553964 (x : ℕ) : w856118 (w553964 x) 0 := Nat.one_le_pow _ _ (Nat.succ_pos _)

theorem v374060 (a b c : ℕ) : max a b + c = max (a + c) (b + c) := by omega
theorem v131860 (a b c : ℕ) : c + max a b = max (c + a) (c + b) := by omega
theorem v394163 (a b c : ℕ) : c * max a b = max (c * a) (c * b) := (Nat.mul_max_mul_left ..).symm

macro "w606267" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply w284317.up; assumption) | exact w938593.v665726 | exact w938593.v122109 | exact w938593.v224196 | exact w938593.v458496 _
  | apply w938593.add | apply w938593.mul | exact w938593.w476123 _ | apply w938593.pow | (apply w938593.v964276; on_goal 2 => assumption))
macro "w864160" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply w284317.lo; assumption) | apply w856118.mul | exact w856118.w476123 _ | apply w856118.pow)

end w357961.v810778.v795747
