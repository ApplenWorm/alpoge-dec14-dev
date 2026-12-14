import P.M75166
set_option autoImplicit false

namespace w456828.Q
def w731930 (k x : ℕ) : ℕ := x ^ 2 ^ k
def w524132 (R : ℕ) : Prop := 65536 ≤ R
theorem w835149 (k x : ℕ) : w731930 (k + 1) x = w731930 k x * w731930 k x := by rw [w731930, w731930, pow_succ, pow_mul, sq]
theorem w506559 (a b x : ℕ) : w731930 a (w731930 b x) = w731930 (a + b) x := by rw [w731930, w731930, w731930, ← pow_mul, ← pow_add, add_comm]
theorem w249048 {a b : ℕ} (h : a ≤ b) (x : ℕ) : w731930 a x ≤ w731930 b x :=
  monotone_nat_of_le_succ (f := fun k => w731930 k x) (fun k => (Nat.le_mul_self _).trans_eq (w835149 k x).symm) h
theorem w765902 (k x : ℕ) : x ≤ w731930 k x := Nat.le_self_pow (by positivity) x
theorem w566885 (k : ℕ) {x y : ℕ} (h : x ≤ y) : w731930 k x ≤ w731930 k y := Nat.pow_le_pow_left h _
theorem w524132.mono {R R' : ℕ} (h : w524132 R) (h' : R ≤ R') : w524132 R' := le_trans h h'
theorem w524132.w731930 {R : ℕ} (h : w524132 R) (j : ℕ) : w524132 (w731930 j R) := h.mono (w765902 j R)
def Le (j R a : ℕ) : Prop := w524132 R → a ≤ w731930 j R
namespace Le
variable {j R a b : ℕ}
theorem v570375 (h : a ≤ R) : Le j R a := fun _ => h.trans (w765902 j R)
theorem v952775 (h : a ≤ 65536 := by norm_num) : Le j R a := fun hR => (h.trans hR).trans (w765902 j R)
theorem v458496 (h : a ≤ 65536) : Le j R a := v952775 h
theorem mul (ha : Le j R a) (hb : Le j R b) : Le (j + 1) R (a * b) := fun hR =>
  (Nat.mul_le_mul (ha hR) (hb hR)).trans_eq (w835149 j R).symm
theorem add (ha : Le j R a) (hb : Le j R b) : Le (j + 1) R (a + b) := fun hR =>
  ((add_le_add (ha hR) (hb hR)).trans_eq (two_mul _).symm).trans
    ((Nat.mul_le_mul_right _ (le_trans (by norm_num) (hR.w731930 j))).trans_eq (w835149 j R).symm)
theorem v728589 (ha : Le j R a) : Le (j + 1) R (a ^ 2) := _root_.sq a ▸ ha.mul ha
theorem pow (i : ℕ) (ha : Le j R a) (hb : b ≤ 2 ^ i) : Le (j + i) R (a ^ b) := fun hR => (Nat.pow_le_pow_left (ha hR) b).trans
  ((Nat.pow_le_pow_right (le_trans (by norm_num) (hR.w731930 j)) hb).trans_eq ((w506559 i j R).trans (by rw [add_comm])))
end Le
def T (k x : ℕ) : ℕ := w731930 k (x + 65536)
theorem w896229 (k x : ℕ) : w524132 (T k x) := (Nat.le_add_left _ _).trans (w765902 k _)
theorem w433651 (k x : ℕ) : x ≤ T k x := (Nat.le_add_right _ _).trans (w765902 k _)
theorem w459084 {j k x y : ℕ} (h : j ≤ k) (h' : x ≤ y) : T j x ≤ T k y :=
  (w249048 h _).trans (w566885 _ (Nat.add_le_add_right h' _))
theorem w161764 {a j k x y : ℕ} (h : a ≤ T j x) (hjk : j ≤ k := by omega) (hxy : x ≤ y := by omega) : a ≤ T k y :=
  h.trans (w459084 hjk hxy)
theorem w718892 {a x : ℕ} (k : ℕ) (h : a ≤ x := by omega) : a ≤ T k x := h.trans (w433651 k x)
theorem w560616 {a n x : ℕ} (j k : ℕ) (h : Le j (T k x) a) (hn : j + k ≤ n := by omega) : a ≤ T n x :=
  w161764 ((h (w896229 k x)).trans_eq (w506559 j k _)) hn le_rfl
theorem w938509 {j k x y : ℕ} (h : y ≤ T k x) : T j y ≤ T (j + k + 1) x :=
  (w566885 j (w560616 1 k (Le.add (j := 0) (.v570375 h) .v952775) le_rfl)).trans_eq ((w506559 _ _ _).trans (by rw [T]; congr 1; omega))
theorem w177507 {j k x y : ℕ} (n : ℕ) (h : y ≤ T k x) (hn : j + k + 1 ≤ n := by omega) : T j y ≤ T n x := w161764 (w938509 h) hn le_rfl
theorem w476123 (k x : ℕ) : 2 ^ k ≤ T k x := (Nat.lt_pow_self (by omega)).le
theorem toT {a k x : ℕ} (h : a ≤ T k x) : a ≤ w456828.T k x := h.trans (by
  clear h
  induction k with
  | zero => exact (pow_one _).le
  | succ k ih => exact ((w835149 _ _).trans_le (Nat.mul_le_mul ih ih)).trans (w456828.v032406 (w456828.w896229 k x)))
theorem w422758 {k x n : ℕ} (h : k + x + 4 ≤ n) : T k x ≤ 2 ^ 2 ^ n := by
  have a : ∀ y i, y + 2 ^ i ≤ 2 ^ (y + i) := fun y i => by
    rw [pow_add]; nlinarith [Nat.lt_two_pow_self (n := y), Nat.one_le_two_pow (n := i)]
  refine (Nat.pow_le_pow_left ((a x 16).trans (Nat.pow_le_pow_right two_pos (a x 4))) _).trans ?_
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))
theorem v247044 {a k x n : ℕ} (h : a ≤ T k x) (w838305 : 2 ≤ x) (hn : k + 5 ≤ n := by omega) : a ≤ x ^ 2 ^ n := by
  have b : 2 ^ 31 ≤ x ^ 31 := Nat.pow_le_pow_left w838305 31
  refine h.trans ((Nat.pow_le_pow_left (show x + 65536 ≤ x ^ 2 ^ 5 by rw [show 2 ^ 5 = 31 + 1 from rfl, pow_succ]; nlinarith) _).trans ?_)
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right two_pos (by omega))

end w456828.Q
