import P.M31363
import P.M05993

set_option autoImplicit false
noncomputable section
namespace w399838.w476069
open w581521 w581521.w476069
open w692049 (w555103)
variable {F F' : ℕ → ℕ} {R k n : ℕ} {P : ∀ {n l : ℕ}, w555103 n l → ℕ → v574918 l → Prop} {X : Prop} {e : X = w581521.w476069.v783589 P}

variable (F P) in
def w053156 : Prop := ∀ n l (H : w555103 n l), Std H → ∀ R, w524132 R → Sc R H.L → ∃ c ≤ F R, 0 < c ∧ ∀ Λ, P H c Λ
variable (F X) in
def w982008 (_ : X = w581521.w476069.v783589 P) : Prop := w053156 F P
theorem w053156.mono (h : w053156 F P) (a : ∀ R, w524132 R → F R ≤ F' R) : w053156 F' P := fun n l H σ R b s =>
  (h n l H σ R b s).imp fun _ c => ⟨c.1.trans (a R b), c.2⟩
theorem w794091 (h : w524132 R) : 99 ≤ R := le_trans (by norm_num) h
theorem w682385 (h : w524132 R) (a : k < R) : w534253 R k ≤ A 1 R := by
  have p : ∀ x, 2 ^ x ≤ ack 3 x := fun x => by have := Nat.one_le_two_pow (n := x); rw [ack_three, pow_add]; omega
  have q : ∀ {x y}, x ≤ y → 2 ^ x ≤ ack 3 y := fun b => (p _).trans (ack_mono_right 3 b)
  have r := Nat.lt_two_pow_self (n := R)
  have s : R * R ≤ 2 ^ R := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ((by omega : 4 ≤ 99).trans (w794091 h))
    clear * -
    induction m with
    | zero => norm_num
    | succ m ih => rw [add_right_comm, pow_succ]; nlinarith
  calc w534253 R k ≤ (2 ^ R) ^ R ^ k := Nat.pow_le_pow_left r.le _
    _ = 2 ^ R ^ (k + 1) := by rw [← pow_mul, pow_succ']
    _ ≤ ack 3 (ack 3 (ack 4 R)) := q (((Nat.pow_le_pow_left r.le _).trans (pow_mul 2 R _).ge).trans
      (q (((Nat.mul_le_mul_left R a).trans s).trans ((p R).trans (ack_mono_left R (by omega : 3 ≤ 4))))))
    _ = ack 4 (R + 1 + 1) := by rw [ack_succ_succ, ack_succ_succ]
    _ ≤ ack 6 R := (ack_succ_right_le_ack_succ_left _ _).trans (ack_succ_right_le_ack_succ_left _ _)
theorem w310490 (g : w265480 F) (h : w524132 R) (a : k ≤ 98 := by omega) : w534253 R k ≤ F R := (w682385 h (by have := w794091 h; omega)).trans
  ((Function.monotone_iterate_of_id_le (f := ack 6) (fun x => (lt_ack_right 6 x).le) (by omega : 1 ≤ 9) R).trans (g.le R))
theorem w982008.to (h : w982008 (w534253 · k) X e) (g : w265480 F) (a : k ≤ 98 := by omega) : w982008 F X e := w053156.mono h fun _ b => w310490 g b a
theorem w560715 {L : w148367 n} (h : w524132 R) (s : Sc R L) : 99 ≤ R ∧ n ≤ R ∧ R ≤ w534253 R 3 ∧ (n + 1) ^ n ≤ w534253 R 3 ∧ n ^ n ≤ w534253 R 3 ∧ n ^ n * n ≤ w534253 R 3 ∧
    99 * w534253 R 3 ≤ w534253 R 4 ∧ 99 * w534253 R 4 ≤ w534253 R 5 ∧ 99 * w534253 R 5 ≤ w534253 R 6 ∧ 99 * w534253 R 6 ≤ w534253 R 7 := by
  have a := w794091 h
  have b := s.1
  have c : (n + 1) ^ (n + 1) ≤ w534253 R 3 := (Nat.pow_le_pow_left (show n + 1 ≤ R ^ 2 by nlinarith) _).trans
    ((pow_mul R 2 _).ge.trans (Nat.pow_le_pow_right (by omega) (by nlinarith [Nat.mul_le_mul a a])))
  have d := (Nat.pow_le_pow_right n.succ_pos n.le_succ).trans c
  exact ⟨a, b, w765902 a, d, (Nat.pow_le_pow_left n.le_succ _).trans d, (Nat.pow_le_pow_left n.le_succ (n + 1)).trans c,
    w227787 a, w227787 a, w227787 a, w227787 a⟩

end w399838.w476069
