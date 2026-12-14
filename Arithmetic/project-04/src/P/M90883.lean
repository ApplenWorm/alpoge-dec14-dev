import P.M92971
import P.M14676
import P.M67588
set_option autoImplicit false
namespace w756626

def A (j : ℕ) : ℕ → ℕ := w930540.A (j + 5)
def U (c x : ℕ) : ℕ := (w930540.A 3)^[c] x
theorem w545652 (j x : ℕ) : A (j + 1) x = (A j)^[x + 99] x := w930540.w545652 (j + 5) x
theorem w894628 (j : ℕ) : Monotone (A j) := w930540.w894628 _
theorem w214441 (j x : ℕ) : x ≤ A j x := w930540.w214441 _ x
theorem w283641 (j : ℕ) {a b x y : ℕ} (h : a ≤ b) (h' : x ≤ y) : (A j)^[a] x ≤ (A j)^[b] y := w930540.w283641 _ h h'
theorem w180749 (j a x : ℕ) : x ≤ (A j)^[a] x := w930540.w180749 _ a x
theorem w844177 (j : ℕ) {n x y : ℕ} (h : n ≤ y + 99) (h' : x ≤ y) : (A j)^[n] x ≤ A (j + 1) y := w930540.w844177 (j + 5) h h'
theorem w881313 {j j' x x' : ℕ} (h : j ≤ j' + 5 := by omega) (h' : x ≤ x' := by omega) : w930540.A j x ≤ A j' x' := w930540.w349825 h h'
theorem w349825 {j j' x x' : ℕ} (h : j ≤ j') (h' : x ≤ x') : A j x ≤ A j' x' := w930540.w349825 (by omega) h'
theorem w162471 {k x y : ℕ} (j : ℕ) (h : k ≤ 99 := by omega) (h' : x ≤ y := by omega) : w456828.T k x ≤ A j y := w930540.w162471 _ h h'
theorem w875098 {i j a x y : ℕ} (h : i ≤ j) (h' : x ≤ y) : (A i)^[a] x ≤ (A j)^[a] y := w930540.w875098 (by omega) h'
theorem up {i j n a x : ℕ} (h : a ≤ (A j)^[n] x) (e : i ≤ j := by omega) : A i a ≤ (A j)^[n + 1] x := w930540.up h (by omega)
theorem w617383 {i i' j x y : ℕ} (e : i ≤ j := by omega) (e' : i' ≤ j := by omega) (h : x ≤ y := by omega) : A i (A i' x) ≤ A (j + 1) y :=
  (up (up (n := 0) h e') e).trans (w844177 j (by omega) le_rfl)
theorem w740871 {i i' i'' j x y : ℕ} (e : i ≤ j := by omega) (e' : i' ≤ j := by omega) (e'' : i'' ≤ j := by omega)
    (h : x ≤ y := by omega) : A i (A i' (A i'' x)) ≤ A (j + 1) y :=
  (up (up (up (n := 0) h e'') e') e).trans (w844177 j (by omega) le_rfl)
theorem w461592 (j x : ℕ) : x + 65536 ≤ A j x := w930540.w461592 _ x
theorem w204339 {a x : ℕ} (j k : ℕ) (h : w456828.Le k (w456828.T 0 x) a) (hk : k ≤ 99 := by omega) : a ≤ A j x := w930540.w204339 _ k h hk
theorem v253444 (x : ℕ) : U 0 x = x := rfl
theorem w185369 {c c' x x' : ℕ} (h : c ≤ c' := by omega) (h' : x ≤ x' := by omega) : U c x ≤ U c' x' := w930540.w283641 3 h h'
theorem w187501 (c x : ℕ) : x ≤ U c x := w930540.w180749 3 c x
theorem w647801 (a b x : ℕ) : U a (U b x) = U (a + b) x := (Function.iterate_add_apply _ a b x).symm
theorem w018871 {a b c x y : ℕ} (h : y ≤ U b x) (e : a + b ≤ c := by omega) : U a y ≤ U c x :=
  (w185369 le_rfl h).trans ((w647801 a b x).trans_le (w185369 e le_rfl))
theorem w736310 {j c x y : ℕ} (h : y ≤ U c x) (e : j ≤ 3 := by omega) : w930540.A j y ≤ U (c + 1) x := w930540.up h e
theorem w545763 {k c x y : ℕ} (h : y ≤ U c x) (e : k ≤ 99 := by omega) : w456828.T k y ≤ U (c + 1) x := (w930540.w162471 3 e le_rfl).trans (w736310 h)
theorem w839805 {a x : ℕ} (c k : ℕ) (h : w456828.Le k (w456828.T 0 (U c x)) a) (hk : k ≤ 99 := by omega) : a ≤ U (c + 1) x :=
  (w930540.w204339 3 k h hk).trans (w736310 le_rfl)
theorem w648175 (c x : ℕ) : x + 65536 ≤ U (c + 1) x := (w930540.w461592 3 x).trans (w736310 (w187501 c x))
theorem w963525 {c n x y : ℕ} (h : c * n ≤ y) (h' : x ≤ y) : (U c)^[n] x ≤ w930540.A 4 y :=
  (congrFun (Function.iterate_mul (w930540.A 3) c n) x).ge.trans (w930540.w844177 3 (by omega) h')
theorem w285636 {c x : ℕ} (h : c ≤ 65536 := by omega) : U c x ≤ (w930540.A 4)^[2] x :=
  have := w930540.w461592 4 x
  w930540.w844177 3 (by omega) (w930540.w214441 4 x)
theorem w029068 {n x y : ℕ} (j : ℕ) (h : n ≤ 99 := by omega) (h' : x ≤ y := by omega) : (w930540.A 4)^[n] x ≤ A j y :=
  (w930540.w844177 4 (by omega) h').trans (w930540.w349825 (by omega) le_rfl)
theorem w940027 {c x y : ℕ} (j : ℕ) (h : c ≤ 65536 := by omega) (h' : x ≤ y := by omega) : U c x ≤ A j y := (w285636 h).trans (w029068 j (by omega) h')
theorem w341392 (m n : ℕ) : ack (m + 1) n = (ack m)^[n + 1] 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [ack_succ_succ, ih, Function.iterate_succ_apply' _ (n + 1)]
theorem w163551 (j x : ℕ) : ack (j + 3) x ≤ w930540.A j x := by
  induction j generalizing x with
  | zero =>
    rw [zero_add, ack_three]
    exact (Nat.sub_le _ _).trans ((Nat.pow_le_pow_right two_pos (by omega : x + 3 ≤ x + 65536)).trans (w930540.w162471 (k := 1) 0))
  | succ j ih =>
    rw [add_right_comm, w341392, w930540.w545652]
    have := w930540.w461592 j x
    exact ((w930540.w894628 j).le_iterate_of_le ih _ 1).trans ((w930540.w283641 j le_rfl (by omega : 1 ≤ w930540.A j x)).trans
      (w930540.w283641 j (a := x + 1 + 1) (by omega) le_rfl))
theorem w452356 {k c x y : ℕ} (h : y ≤ U c x) : w399838.A k y ≤ U (k + c) x :=
  ((w930540.w894628 3).le_iterate_of_le (w163551 3) k y).trans (w018871 h le_rfl)
theorem w779923 (j : ℕ) : w399838.w265480 (A j) := ⟨w894628 j, fun R => (w452356 (c := 0) le_rfl).trans (w940027 j)⟩
attribute [irreducible] A U
end w756626
