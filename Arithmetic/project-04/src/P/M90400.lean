import Mathlib

set_option autoImplicit false
namespace w258468.W
def w199358 (k j x : ℕ) : ℕ := (ack k)^[j] x
variable {k k' j j' x x' a b C : ℕ}
theorem w126979 : w199358 k j x = (ack k)^[j] x := rfl
theorem w602167 : w199358 k (j + 1) x = ack k (w199358 k j x) := Function.iterate_succ_apply' _ j x
theorem w237640 : w199358 k j (w199358 k j' x) = w199358 k (j + j') x := (Function.iterate_add_apply _ j j' x).symm
theorem w027287 : x ≤ w199358 k j x := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right k x).le) j x
theorem w235323 (e : k ≤ k') (h : j ≤ j') (h' : x ≤ x') : w199358 k j x ≤ w199358 k' j' x' := ((ack_mono_right k).iterate_le_of_le (fun y => ack_mono_left y e) j x).trans
  (((ack_mono_right k').iterate j h').trans (Function.monotone_iterate_of_id_le (fun x => (lt_ack_right k' x).le) h x'))
theorem w895310 : w199358 k j x ≤ ack (k + 1) (j + x) := by
  induction j with
  | zero => exact (Nat.zero_add x).symm ▸ (lt_ack_right _ _).le
  | succ n ih =>
    rw [w602167, Nat.add_right_comm, ack_succ_succ]
    exact ack_mono_right _ ih
theorem v847862 : 2 ^ x ≤ ack 3 x := by
  have := Nat.one_le_two_pow (n := x)
  rw [ack_three, pow_add]
  omega
theorem w641148 (e : 6 ≤ k) : (x + 2) ^ (x + 2) ≤ ack k x ∧ 250 ≤ ack k x := by
  have p : w199358 3 3 x ≤ ack k x := w895310.trans (((ack_mono_right 4 (by have := add_lt_ack (4 + 1) x; omega)).trans_eq (ack_succ_succ 4 x).symm).trans
    ((ack_succ_right_le_ack_succ_left 5 x).trans (ack_mono_left x e)))
  have q : 2 * x + 4 ≤ ack 3 x := by
    have := ack_strictMono_left x (show 2 < 3 by omega)
    simp only [ack_two] at this
    omega
  have t : x + 2 ≤ 2 ^ (x + 2) := Nat.lt_two_pow_self.le
  have r : (x + 2) * (x + 2) ≤ ack 3 (ack 3 x) := (Nat.mul_le_mul t t).trans ((pow_add 2 _ _).symm.trans_le ((Nat.pow_le_pow_right two_pos (by omega)).trans v847862))
  refine ⟨(Nat.pow_le_pow_left t _).trans ((pow_mul 2 _ _).symm.trans_le ((Nat.pow_le_pow_right two_pos r).trans (v847862.trans p))), le_trans ?_ p⟩
  have s : 16 ≤ ack 3 (ack 3 x) := (Nat.pow_le_pow_right two_pos (show 4 ≤ ack 3 x by omega)).trans v847862
  exact le_trans (by norm_num) ((Nat.pow_le_pow_right two_pos s).trans v847862)
attribute [irreducible] w199358
abbrev E := w199358 7
abbrev w488775 (k j x a : ℕ) : Prop := a ≤ w199358 k j x
namespace w488775
theorem v570375 (h : a ≤ x := by omega) : w488775 k j x a := h.trans w027287
theorem mono (h : w488775 k j x a) (e : j ≤ j' := by norm_num) : w488775 k j' x a := h.trans (w235323 le_rfl e le_rfl)
theorem v987712 (h : C ≤ w199358 k' j' a) (ha : w488775 k j x a) (e : k' ≤ k := by omega) : w488775 k (j' + j) x C := (h.trans (w235323 e le_rfl ha)).trans_eq w237640
theorem v952775 (h : a ≤ 250 := by norm_num) (e : 6 ≤ k := by omega) : w488775 k (j + 1) x a := (h.trans (w641148 e).2).trans_eq w602167.symm
theorem pow (ha : w488775 k j x a) (hb : w488775 k j x b) (e : 6 ≤ k := by omega) : w488775 k (j + 1) x (a ^ b) :=
  ((Nat.pow_le_pow_left (Nat.le_add_right_of_le ha) _).trans ((Nat.pow_le_pow_right (by omega) (Nat.le_add_right_of_le hb)).trans (w641148 e).1)).trans_eq w602167.symm
theorem v728589 (h : a ≤ (w199358 k j x + 2) * (w199358 k j x + 2)) (e : 6 ≤ k) : w488775 k (j + 1) x a :=
  (h.trans ((pow_two _).symm.trans_le ((Nat.pow_le_pow_right (by omega) (by omega)).trans (w641148 e).1))).trans_eq w602167.symm
theorem mul (ha : w488775 k j x a) (hb : w488775 k j x b) (e : 6 ≤ k := by omega) : w488775 k (j + 1) x (a * b) := v728589 (Nat.mul_le_mul (Nat.le_add_right_of_le ha) (Nat.le_add_right_of_le hb)) e
theorem add (ha : w488775 k j x a) (hb : w488775 k j x b) (e : 6 ≤ k := by omega) : w488775 k (j + 1) x (a + b) := v728589 (by nlinarith) e
theorem v639272 (ha : w488775 k j x a) (h : b ≤ 4 := by omega) (e : 6 ≤ k := by omega) : w488775 k (j + 1) x (a + b) := v728589 (by nlinarith) e
theorem v236714 (ha : w488775 k j x a) (e : 6 ≤ k := by omega) : w488775 k (j + 1) x a.factorial := (Nat.factorial_le_pow a).trans (pow ha ha e)
theorem max (ha : w488775 k j x a) (hb : w488775 k j x b) : w488775 k j x (max a b) := max_le ha hb
theorem v480059 (h : C ≤ w199358 k b a) (ha : w488775 (k + 1) j x a) (hb : w488775 (k + 1) j x b) (e : 5 ≤ k := by omega) : w488775 (k + 1) (j + 2) x C :=
  (h.trans (w895310.trans (ack_mono_right _ (add hb ha)))).trans_eq w602167.symm
theorem v549216 (f : ℕ → ℕ) (h : ∀ i, f (i + 1) ≤ w199358 k j (f i)) (i : ℕ) : w488775 k (j * i) (f 0) (f i) := by
  induction i with
  | zero => exact w027287
  | succ i ih => exact (v987712 (h i) ih).mono (le_of_eq (by ring))
end w488775
example (s : ℕ) : (s + 2) ^ (s + 2) ^ 9 ≤ E (100 ^ 1) s := w488775.mono (j := 3) (.pow (.v639272 .v570375) (.pow (.v639272 .v570375) .v952775))
end w258468.W
