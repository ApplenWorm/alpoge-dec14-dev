import P.M90806

set_option autoImplicit false
namespace w399838.J
variable {m i : ℕ} {F : Sc} {X : Sc → Prop}
theorem w084611 (h : 6 ≤ m) (b : i ≤ 9000) (R : ℕ) : 9 * 99 ^ i ≤ ack (m + 1) R := by
  have p : ∀ x, 2 ^ x ≤ ack 3 x := fun x => by have := Nat.two_pow_pos x; rw [ack_three, pow_add]; omega
  have a : 9 * 99 ^ i ≤ 2 ^ (4 + 7 * i) := by
    rw [pow_add, pow_mul]; exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) i)
  have c : 4 + 7 * i ≤ ack 4 1 := by
    rw [ack_succ_succ 3 0, ack_succ_zero 3, ack_three, ack_three]; omega
  refine a.trans ((p _).trans ((v104270 3 c).trans ?_))
  rw [← ack_succ_succ 3 1]
  exact ((ack_succ_right_le_ack_succ_left 4 1).trans (ack_succ_right_le_ack_succ_left 5 0)).trans (ack_le_ack (by omega) R.zero_le)
theorem w209477 (h : 6 ≤ m) (b : i ≤ 9000) : Le (m + 1) 3 (w733626^[i] (B m)) := fun R => by
  have u := w084611 h b R
  have v := (lt_ack_right (m + 1) R).le
  have w : 3 ≤ ack (m + 1) R := le_trans (by have := Nat.pow_pos (n := i) (by decide : 0 < 99); omega) u
  rw [w433148, B, ← Function.iterate_mul]
  exact (w424496 ..).trans (v104270 _ ((by omega : _ ≤ R + 9 * 99 ^ i * 1).trans (v728589 (by omega) w v u (by omega))))
theorem w979369 (h : 6 ≤ m) (b : i ≤ 9000) : Le (m + 1) 5 (w399838.v023688 (w733626^[i] (B m))) := fun R => by
  have t := w209477 h b R
  have k := fun {a b} => Function.monotone_iterate_of_id_le (fun x => (lt_ack_right (m + 1) x).le) (a := a) (b := b)
  have u := (w084611 h b R).trans (k (by decide : 1 ≤ 3) R)
  have w : 3 ≤ (ack (m + 1))^[3] R := le_trans (by have := Nat.pow_pos (n := i) (by decide : 0 < 99); omega) u
  unfold w399838.v023688
  generalize w733626^[i] (B m) R = y at t
  rw [w433148, B, ← Function.iterate_mul, ← Function.iterate_mul, ← mul_assoc]
  exact (w424496 ..).trans (v104270 _ (v728589 (by omega) w (k (by decide : 0 ≤ 3) R) u t))
theorem w196953.w814071 (M : v858877 X) (k : ℕ) (h : w265480 (B m) → X (w733626^[k] (w399838.v023688 (w733626^[i] (B m))))) (a : 6 ≤ m := by decide) (b : i ≤ 9000 := by decide) :
    w196953 (m + 1) k X := fun _ _ l => M _ _ (w761155 (w603612 (w806650 (w834767 a) i)) ((w979369 a b).B.trans l) k) (h (w834767 a))
theorem w861866 (a : 6 ≤ m) (b : i ≤ 9000) (R : ℕ) (h : w524132 R) : w733626^[i] (B m) R ≤ ack (m + 2) R := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (by decide : 3 ≤ 65536) h)
  refine (w209477 a b _).trans ?_
  rw [ack_succ_succ (m + 1) (r + 2), ack_succ_succ (m + 1) (r + 1), ack_succ_succ (m + 1) r]
  exact v104270 _ (v104270 _ (v104270 _ (le_trans (by omega) (add_lt_ack (m + 1 + 1) r).le)))
theorem w196953.w969268 (M : v858877 X) (k j : ℕ) (T : Sc → Sc) (e : ∀ G, T G = w733626^[k] (w399838.v023688 (w733626^[j] G)))
    (h : ∀ F, w265480 F → B m ≤ F → X (T (w733626^[i] F))) (a : 6 ≤ m := by decide) (b : j + i ≤ 9000 := by decide) : w196953 (m + 1) k X :=
  .w814071 M k (fun g => by rw [Function.iterate_add_apply, ← e]; exact h _ g le_rfl) a b
theorem w196953.w732342 (h : ∀ F G, w265480 F → B m ≤ F → (∀ R, w399838.v023688 (w733626 (w733626^[i] F)) R ≤ G R) → X G) (a : 6 ≤ m := by decide)
    (b : i + 1 ≤ 9000 := by decide) : w196953 (m + 1) 0 X := fun G _ l =>
  h _ G (w834767 a) le_rfl (by have := (w979369 a b).B.trans l; rwa [Function.iterate_succ_apply'] at this)
theorem w558048 (h : w196953 m i w811516) (a : 6 ≤ m ∧ m ≤ 11 := by decide) (b : i ≤ 9000 := by decide) : w811516 w042989 :=
  (h _ (w834767 a.1) le_rfl).imp fun _ n => w594520 n fun R r => (w861866 a.1 b R r).trans (ack_mono_left R (by omega))
theorem w157386 (e : F = B m) (i : ℕ) (a : 6 ≤ m ∧ m ≤ 16 := by decide) (b : i ≤ 9000 := by decide) (R : ℕ) (r : w524132 R) :
    w733626^[i] F R ≤ ack 18 R := e ▸ (w861866 a.1 b R r).trans (ack_mono_left R (by omega))
theorem w760360 (G : Sc) : w733626^[5] G = w733626 (w733626 (w733626 (w733626 (w733626 G)))) := by rw [Function.iterate_succ_apply', w532452]
theorem w852352 (G : Sc) : w733626^[6] G = w733626 (w733626 (w733626 (w733626 (w733626 (w733626 G))))) := by rw [Function.iterate_succ_apply', w760360]
def w245618 (k : ℕ) (F : Sc) : Prop := ∀ R, A k R ≤ F R
theorem w804643 {k : ℕ} (g : w265480 F) (h : k ≤ 9 := by decide) : w245618 k F := fun R => (w693945.w743159 h).trans (g.le R)
theorem w763453 {k : ℕ} (g : w265480 F) (h : k ≤ 882 := by decide) : w245618 k (w733626 F) := fun R =>
  (((v104270 6).iterate k) (v124077 g R)).trans (w894974 g h)
end w399838.J
