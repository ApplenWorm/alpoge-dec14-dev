import P.M26075
import P.M44363
import P.M28530

namespace w439130.E
open v896959 w351061

namespace w980052

theorem w808776 (h y c : ℕ) : w719260 h y + c ≤ w719260 h (y + c) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos ih)
    have h1 : c < 2 ^ c := Nat.lt_two_pow_self
    have h2 : 0 < 2 ^ w719260 h y := Nat.two_pow_pos _
    rw [w719260, pow_add]
    nlinarith

theorem w834081 (h : ℕ) {y y' : ℕ} (hy : y ≤ y') : w719260 h y ≤ w719260 h y' := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hy
  exact (Nat.le_add_right _ c).trans (w808776 h y c)

theorem w742445 (h y : ℕ) : y ≤ w719260 h y := by
  simpa using (Nat.le_add_left y _).trans (w808776 h 0 y)

def w098372 (h y c a : ℕ) : Prop := a ≤ 2 ^ 2 ^ w719260 h (y + c)

variable {h y c c' a b : ℕ}

theorem w098372.mono (ha : w098372 h y c a) (hc : c ≤ c') : w098372 h y c' a :=
  ha.trans (w834081 (h + 2) (Nat.add_le_add_left hc y))
theorem w098372.v558824 (ha : w098372 h y c a) (hb : b ≤ a) : w098372 h y c b := hb.trans ha
theorem w397003 (ha : a ≤ 2 ^ (y + c)) : w098372 h y c a :=
  ha.trans (Nat.pow_le_pow_right two_pos (w742445 (h + 1) _))
theorem w049637 (hy : 20 ≤ y) (a : ℕ) (ha : a ≤ 2 ^ 20 := by norm_num) : w098372 h y 0 a :=
  w397003 (ha.trans (Nat.pow_le_pow_right two_pos hy))
theorem w098372.pow (ha : w098372 h y c a) (e : ℕ) : w098372 h y (c + e) (a ^ e) := by
  refine (Nat.pow_le_pow_left ha e).trans ?_
  rw [← pow_mul, ← add_assoc]
  refine Nat.pow_le_pow_right two_pos (le_trans ?_ (Nat.pow_le_pow_right two_pos (w808776 h _ e)))
  rw [pow_add]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
theorem w098372.mul (ha : w098372 h y c a) (hb : w098372 h y c' b) : w098372 h y (max c c' + 2) (a * b) :=
  (w098372.pow (a := 2 ^ 2 ^ w719260 h (y + max c c')) le_rfl 2).v558824
    ((Nat.mul_le_mul (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans (sq _).ge)
theorem w098372.add (ha : w098372 h y c a) (hb : w098372 h y c' b) : w098372 h y (max c c' + 2) (a + b) := by
  refine (w098372.pow (a := 2 ^ 2 ^ w719260 h (y + max c c')) le_rfl 2).v558824
    ((Nat.add_le_add (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans ?_)
  rw [sq, ← two_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.two_pow_pos _).ne' 2)
theorem w098372.exp (ha : w098372 h y c a) : w098372 (h + 1) y c (2 ^ a) := Nat.pow_le_pow_right two_pos ha
theorem w098372.up (ha : w098372 h y c a) : w098372 (h + 1) y c a := ha.exp.v558824 Nat.lt_two_pow_self.le
theorem w098372.v994885 (ha : w098372 (h + 1) y c a) (hb : w098372 h y c' b) : w098372 (h + 1) y (max c c' + 2) (a ^ b) :=
  (w098372.mul (a := 2 ^ 2 ^ w719260 h (y + c)) le_rfl hb).exp.v558824
    ((Nat.pow_le_pow_left ha b).trans (pow_mul 2 _ b).ge)
theorem w098372.w340776 (ha : w098372 h y c a) : w098372 h (y + c) 0 a := ha
theorem w098372.w505967 (ha : w098372 h (y + c) c' a) : w098372 h y (c + c') a := by
  rwa [w098372, ← add_assoc]

variable (hy : 20 ≤ y) {k : ℕ} (hk : w098372 h y 0 k)
include hy hk

omit hy hk

theorem w773648 (S N : ℕ) : v692232.w038215 S N + 1 ≤ (N + 1) ^ 2 ^ S := by
  induction S with
  | zero => simp [v692232.w038215]
  | succ S ih =>
    rw [v692232.w038215, Function.iterate_succ_apply', pow_succ 2, pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left ih 2)
    rw [v692232.w269027, v692232.w038215]
    nlinarith

end w980052
open w980052

end w439130.E
