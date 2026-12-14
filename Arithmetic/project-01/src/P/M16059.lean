import Mathlib
import P.M29524

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w160848

theorem w506559 (a b x : ℕ) : w731930 a (w731930 b x) = w731930 (a + b) x := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [w835149, ih, show a + 1 + b = (a + b) + 1 by omega, w835149]

theorem w841302 (k x : ℕ) : w731930 k x ≤ w731930 (k + 1) x := by
  rw [w835149]; exact Nat.lt_two_pow_self.le

theorem w249048 {a b : ℕ} (h : a ≤ b) (x : ℕ) : w731930 a x ≤ w731930 b x :=
  monotone_nat_of_le_succ (f := fun k => w731930 k x) (fun k => w841302 k x) h

theorem w765902 (k x : ℕ) : x ≤ w731930 k x := w249048 (Nat.zero_le k) x

theorem w566885 (k : ℕ) {x y : ℕ} (h : x ≤ y) : w731930 k x ≤ w731930 k y := by
  induction k with
  | zero => exact h
  | succ k ih => rw [w835149, w835149]; exact Nat.pow_le_pow_right (by norm_num) ih

theorem w524132.mono {M M' : ℕ} (h : w524132 M) (h' : M ≤ M') : w524132 M' := le_trans h h'

theorem w524132.w731930 {M : ℕ} (h : w524132 M) (k : ℕ) : w524132 (w731930 k M) := h.mono (w765902 k M)

theorem w524132.v029958 {M : ℕ} (h : w524132 M) : (65536 : ℝ) ≤ M := by exact_mod_cast (show 65536 ≤ M from h)

theorem w524132.v049081 {M : ℕ} (h : w524132 M) {c : ℕ} (hc : c ≤ 1000) : M ^ c ≤ 2 ^ M := by
  have h' : 65536 ≤ M := h
  obtain ⟨q, hq⟩ : ∃ q, q = M / 1000 := ⟨_, rfl⟩
  have w636213 : 65 ≤ q := by omega
  have key : ∀ q, 65 ≤ q → 1000 * (q + 1) ≤ 2 ^ q := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => norm_num
    | succ q hq ih => rw [pow_succ]; omega
  have h1 : M ≤ 2 ^ q := le_trans (by omega) (key q w636213)
  calc M ^ c ≤ (2 ^ q) ^ c := Nat.pow_le_pow_left h1 c
    _ = 2 ^ (q * c) := by rw [← pow_mul]
    _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by nlinarith [Nat.div_mul_le_self M 1000])

theorem up {M k c a : ℕ} (h : w524132 M) (hc : c ≤ 1000) (ha : a ≤ w731930 k M ^ c) : a ≤ w731930 (k + 1) M :=
  le_trans ha (by rw [w835149]; exact (h.w731930 k).v049081 hc)

theorem w699019 {M k c a b : ℕ} (h : w524132 M) (hc : c ≤ 999) (ha : a ≤ w731930 (k + 1) M)
    (hb : b ≤ w731930 k M ^ c) : a ^ b ≤ w731930 (k + 2) M := by
  rw [w835149] at ha
  calc a ^ b ≤ (2 ^ w731930 k M) ^ b := Nat.pow_le_pow_left ha b
    _ = 2 ^ (w731930 k M * b) := by rw [← pow_mul]
    _ ≤ 2 ^ w731930 (k + 1) M := Nat.pow_le_pow_right (by norm_num)
        (up h (c := c + 1) (by omega) (by rw [pow_succ']; exact Nat.mul_le_mul_left _ hb))
    _ = w731930 (k + 2) M := (w835149 _ _).symm

theorem v105993 (M : ℕ) : T 0 M = M := rfl
theorem w030400 (a b M : ℕ) : T a (w731930 b M) = T (a + b) M := by unfold T; rw [w506559]
theorem w031653 (k M : ℕ) : T (k + 1) M = 2 ^ w731930 k M := by unfold T; rw [w835149]; push_cast; rfl
theorem w957347 {M : ℕ} (h : w524132 M) (k : ℕ) : (65536 : ℝ) ≤ T k M := (h.w731930 k).v029958
theorem w012339 {a b : ℕ} (h : a ≤ b) (M : ℕ) : T a M ≤ T b M := by
  unfold T; exact_mod_cast w249048 h M
theorem w459084 (k : ℕ) {x y : ℕ} (h : x ≤ y) : T k x ≤ T k y := by
  unfold T; exact_mod_cast w566885 k h
theorem w528409 {M k c : ℕ} (h : w524132 M) (hc : c ≤ 1000) : T k M ^ c ≤ T (k + 1) M := by
  unfold T; exact_mod_cast up h hc le_rfl

theorem w048482 {M k c : ℕ} {x : ℝ} (h : w524132 M) (hc : c ≤ 999) (hx : x ≤ T k M ^ c) :
    Real.exp x ≤ T (k + 2) M := by
  have h3 : (3 : ℕ) ≤ w731930 (k + 1) M := le_trans (by norm_num) (show 65536 ≤ _ from h.w731930 (k + 1))
  have h1 : 3 ^ (w731930 k M ^ c) ≤ w731930 (k + 2) M := w699019 h hc h3 le_rfl
  have h2 : Real.exp x ≤ Real.exp 1 ^ (w731930 k M ^ c) := by
    rw [← Real.exp_nat_mul, mul_one]
    apply Real.exp_le_exp.2
    unfold T at hx
    exact_mod_cast hx
  have h4 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  calc Real.exp x ≤ Real.exp 1 ^ (w731930 k M ^ c) := h2
    _ ≤ 3 ^ (w731930 k M ^ c) := pow_le_pow_left₀ (Real.exp_pos 1).le h4 _
    _ ≤ T (k + 2) M := by unfold T; exact_mod_cast h1

end w160848
