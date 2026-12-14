import P.M02019

set_option autoImplicit false
namespace w399838.J
abbrev Sc := ℕ → ℕ
def B (m : ℕ) : Sc := (ack m)^[9]
def w196953 (m i : ℕ) (X : Sc → Prop) : Prop := ∀ F, w265480 F → B m ≤ F → X (w733626^[i] F)
def v858877 (X : Sc → Prop) : Prop := ∀ F G, (∀ R, F R ≤ G R) → X F → X G
variable {m m' i i' : ℕ} {F G : Sc} {X : Sc → Prop}

theorem v124077 (g : w265480 F) (R : ℕ) : R ≤ F R := (w693945.v381367 le_rfl).trans (g.le R)
theorem w844177 (g : w265480 F) {a b : ℕ} (h : a ≤ b) (R : ℕ) : F^[a] R ≤ F^[b] R := Function.monotone_iterate_of_id_le (v124077 g) h R
theorem w671028 (g : w265480 F) (R : ℕ) : F R ≤ w733626 F R := w844177 g (a := 1) (by decide) R
theorem w308532 (g : w265480 F) : w265480 (w733626 F) := ⟨g.mono.iterate _, fun R => (g.le R).trans (w671028 g R)⟩
theorem w806650 (g : w265480 F) (i : ℕ) : w265480 (w733626^[i] F) := by
  induction i with
  | zero => exact g
  | succ i h => rw [Function.iterate_succ_apply']; exact w308532 h
theorem w180749 (g : w265480 F) (i : ℕ) : F ≤ w733626^[i] F := by
  induction i with
  | zero => exact le_rfl
  | succ i h => rw [Function.iterate_succ_apply']; exact fun R => (h R).trans (w671028 (w806650 g i) R)
theorem v585129 (g : w265480 F) (R : ℕ) : 1 ≤ F R := ((ack_pos 6 _).trans_eq (w693945.w160126 (j := 8)).symm).trans_le (g.le R)
theorem w218692 (g : w265480 F) (R : ℕ) : F R ≤ v023688 F R := w844177 g (a := 1) (v585129 g R) R
theorem w603612 (g : w265480 F) : w265480 (v023688 F) :=
  ⟨fun _ _ h => (w844177 g (g.mono h) _).trans (g.mono.iterate _ h), fun R => (g.le R).trans (w218692 g R)⟩
theorem v104270 (m : ℕ) : Monotone (ack m) := ack_mono_right m
theorem w503114 (h : m ≤ m') : B m ≤ B m' := (v104270 m).iterate_le_of_le (fun R => ack_mono_left R h) 9
theorem w834767 (h : 6 ≤ m) : w265480 (B m) := ⟨(v104270 m).iterate _, w503114 h⟩
theorem w925203 (m R : ℕ) : ack m R ≤ B m R := Function.monotone_iterate_of_id_le (fun x => (lt_ack_right m x).le) (by decide : 1 ≤ 9) R

theorem w196953.at (h : w196953 m i X) (g : w265480 F) (l : B m' ≤ F) (i' : ℕ) (a : m ≤ m' := by decide) (b : i ≤ i' := by decide) : X (w733626^[i'] F) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le b
  rw [Function.iterate_add_apply]
  exact h _ (w806650 g k) (((w503114 a).trans l).trans (w180749 g k))
theorem w196953.v940888 (k : ℕ) (h : ∀ F, w265480 F → B m ≤ F → X (w733626^[k] (w733626^[i] F))) : w196953 m (k + i) X := fun F g l => by
  rw [Function.iterate_add_apply]; exact h F g l
theorem w196953.v873229 (h : ∀ F, w265480 F → B m ≤ F → X (w733626 (w733626^[i] F))) : w196953 m (1 + i) X := .v940888 1 h
theorem w196953.v310244 (h : ∀ F, w265480 F → B m ≤ F → X (w733626 (w733626 (w733626^[i] F)))) : w196953 m (2 + i) X := .v940888 2 h
theorem w196953.w624511 (h : ∀ F, w265480 F → B m ≤ F → X (w733626 (w733626 (w733626 (w733626^[i] F))))) : w196953 m (3 + i) X := .v940888 3 fun F g l => by
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]; exact h F g l

theorem w424496 (m c R : ℕ) : (ack m)^[c] R ≤ ack (m + 1) (R + c) := by
  induction c with
  | zero => exact (lt_ack_right _ _).le
  | succ c h => rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact v104270 m h
theorem w433148 (F : Sc) (i : ℕ) : w733626^[i] F = F^[99 ^ i] := by
  induction i with
  | zero => rfl
  | succ i h => rw [Function.iterate_succ_apply', h, w733626, pow_succ, Function.iterate_mul]
theorem w531275 (h : 6 ≤ m) (b : i ≤ 999) (R : ℕ) : 9 * 99 ^ i ≤ ack (m + 1) R := by
  have p : ∀ x, 2 ^ x ≤ ack 3 x := fun x => by have := Nat.two_pow_pos x; rw [ack_three, pow_add]; omega
  have a : 9 * 99 ^ i ≤ 2 ^ (4 + 7 * i) := by
    rw [pow_add, pow_mul]; exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) i)
  have c : 4 + 7 * i ≤ ack 4 1 := by
    rw [ack_succ_succ 3 0, ack_succ_zero 3, ack_three, ack_three]; omega
  refine a.trans ((p _).trans ((v104270 3 c).trans ?_))
  rw [← ack_succ_succ 3 1]
  exact ((ack_succ_right_le_ack_succ_left 4 1).trans (ack_succ_right_le_ack_succ_left 5 0)).trans (ack_le_ack (by omega) R.zero_le)
theorem v728589 (h : 6 ≤ m) {x a b c : ℕ} (p : 3 ≤ x) (ha : a ≤ x) (hb : b ≤ x) (hc : c ≤ x) : a + b * c ≤ ack m x := by
  have := Nat.mul_le_mul hb hc
  have e : x ^ 3 ≤ ack m x := (Nat.pow_le_pow_right (by omega) p).trans ((w693945.v512875 x).trans (ack_mono_left x h))
  nlinarith
def Le (m j : ℕ) (F : Sc) : Prop := ∀ R, F R ≤ (ack m)^[j] R
theorem w414664 (h : 6 ≤ m) (b : i ≤ 999) : Le (m + 1) 3 (w733626^[i] (B m)) := fun R => by
  have u := w531275 h b R
  have v := (lt_ack_right (m + 1) R).le
  have w : 3 ≤ ack (m + 1) R := le_trans (by have := Nat.pow_pos (n := i) (by decide : 0 < 99); omega) u
  rw [w433148, B, ← Function.iterate_mul]
  exact (w424496 ..).trans (v104270 _ ((by omega : _ ≤ R + 9 * 99 ^ i * 1).trans (v728589 (by omega) w v u (by omega))))
theorem w904261 (h : 6 ≤ m) (b : i ≤ 999) : Le (m + 1) 5 (v023688 (w733626^[i] (B m))) := fun R => by
  have t := w414664 h b R
  have k := fun {a b} => Function.monotone_iterate_of_id_le (fun x => (lt_ack_right (m + 1) x).le) (a := a) (b := b)
  have u := (w531275 h b R).trans (k (by decide : 1 ≤ 3) R)
  have w : 3 ≤ (ack (m + 1))^[3] R := le_trans (by have := Nat.pow_pos (n := i) (by decide : 0 < 99); omega) u
  unfold v023688
  generalize w733626^[i] (B m) R = y at t
  rw [w433148, B, ← Function.iterate_mul, ← Function.iterate_mul, ← mul_assoc]
  exact (w424496 ..).trans (v104270 _ (v728589 (by omega) w (k (by decide : 0 ≤ 3) R) u t))
theorem Le.B {j} (h : Le m j F) (a : j ≤ 9 := by decide) : F ≤ B m := fun R =>
  (h R).trans (Function.monotone_iterate_of_id_le (fun x => (lt_ack_right m x).le) a R)
theorem w761155 (g : w265480 F) (h : F ≤ G) (k : ℕ) : w733626^[k] F ≤ w733626^[k] G := by
  rw [w433148, w433148]; exact g.mono.iterate_le_of_le h _
theorem w196953.v023688 (M : v858877 X) (k : ℕ) (h : w265480 (B m) → X (w733626^[k] (v023688 (w733626^[i] (B m))))) (a : 6 ≤ m := by decide) (b : i ≤ 999 := by decide) :
    w196953 (m + 1) k X := fun _ _ l => M _ _ (w761155 (w603612 (w806650 (w834767 a) i)) ((w904261 a b).B.trans l) k) (h (w834767 a))
theorem fin (a : 6 ≤ m) (b : i ≤ 999) (R : ℕ) (h : w524132 R) : w733626^[i] (B m) R ≤ ack (m + 2) R := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (by decide : 3 ≤ 65536) h)
  refine (w414664 a b _).trans ?_
  rw [ack_succ_succ (m + 1) (r + 2), ack_succ_succ (m + 1) (r + 1), ack_succ_succ (m + 1) r]
  exact v104270 _ (v104270 _ (v104270 _ (le_trans (by omega) (add_lt_ack (m + 1 + 1) r).le)))
end w399838.J
