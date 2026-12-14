import P.M06259

set_option autoImplicit false
namespace w837530
open w399838 (w524132 A w265480 w733626 v023688 w123946)
open w299695 (E)
variable {F : ℕ → ℕ} {R R' k m n : ℕ}
theorem w470592 (k x : ℕ) : w299695.w731930 k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    have e : ack 4 (x + (k + 1)) = ack 3 (ack 4 (x + k)) := ack_succ_succ 3 _
    have := Nat.pow_le_pow_right two_pos ih
    have h : 1 ≤ 2 ^ ack 4 (x + k) := Nat.one_le_two_pow
    rw [e, ack_three, pow_add, w299695.w731930]; omega
theorem w671346 (k R : ℕ) : E k R ≤ ack 5 (R + 2 * k) := by
  induction k with
  | zero => exact (lt_ack_right 5 R).le
  | succ k ih =>
    have e : ∀ y, ack 5 (y + 1) = ack 4 (ack 5 y) := ack_succ_succ 4
    have := ack_mono_left (E k R) (show 2 ≤ 4 by norm_num)
    simp only [ack_two] at this
    rw [show R + 2 * (k + 1) = R + 2 * k + 1 + 1 by ring, e, e]
    exact (w470592 _ _).trans (ack_mono_right 4 ((show E k R + E k R ≤ _ by omega).trans (this.trans (ack_mono_right 4 ih))))
theorem w978724 (h : 2 * k ≤ R) (h0 : 0 < R) : E k R ≤ ack 6 R := by
  obtain ⟨R, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  have := ack_mono_left R (show 2 ≤ 6 by norm_num)
  simp only [ack_two] at this
  exact ((w671346 _ _).trans (ack_mono_right 5 (show _ ≤ ack 6 R by omega))).trans (ack_succ_succ 5 R).ge
theorem w599283 (h : m ≤ n) (R : ℕ) : A m R ≤ A n R := Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R
theorem w802943 {z : ℂ} (h : w123946 R z) (l : R ≤ R') : w123946 R' z :=
  let ⟨P, a, b, c, d⟩ := h; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩
variable (g : w265480 F)
include g
theorem w576097 (R : ℕ) : R < F R := (lt_ack_right 6 R).trans_le ((w599283 (m := 1) (n := 9) (by norm_num) R).trans (g.le R))
theorem w805401 (h : m ≤ n) (R : ℕ) : F^[m] R ≤ F^[n] R := Function.monotone_iterate_of_id_le (fun x => (w576097 g x).le) h R
theorem w922984 (h : R' ≤ F^[m] R) : F R' ≤ F^[m + 1] R := (g.mono h).trans (Function.iterate_succ_apply' F m R).ge
theorem w029068 (b : w524132 R') (h : R' ≤ F^[m] R) (l : k ≤ 999 := by norm_num) : E k R' ≤ F^[m + 1] R :=
  have : 65536 ≤ R' := b
  (((w978724 (by omega) (by omega)).trans (w599283 (m := 1) (n := 9) (by norm_num) R')).trans (g.le R')).trans (w922984 g h)
theorem w283641 (n R : ℕ) : A (9 * n) R ≤ F^[n] R := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [show 9 * (n + 1) = 9 + 9 * n by ring, A, Function.iterate_add_apply]
    exact (g.le _).trans (w922984 g ih)
theorem w324098 (h : m ≤ 99 * (R + 1)) : F^[m] R ≤ w399838.v023688 (w733626 F) R := by
  rw [w399838.v023688, w733626, ← Function.iterate_mul]
  exact w805401 g (h.trans (Nat.mul_le_mul_left _ ((w576097 g R).trans_le (w805401 (m := 1) (n := 99) g (by norm_num) R)))) R
theorem w308532 : w265480 (w733626 F) := ⟨g.mono.iterate 99, fun R => (g.le R).trans (w805401 (m := 1) (n := 99) g (by norm_num) R)⟩
theorem w603612 : w265480 (w399838.v023688 F) := ⟨fun _ _ h => (g.mono.iterate _ h).trans (w805401 g (g.mono h) _),
  fun R => (g.le R).trans (w805401 (m := 1) g (Nat.zero_lt_of_lt (w576097 g R)) R)⟩
end w837530
