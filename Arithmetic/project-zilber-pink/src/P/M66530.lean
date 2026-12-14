import P.M83926
import P.M64508
import P.M02019
import P.M90223
import P.M25418
import P.M67266
import P.M18263

set_option autoImplicit false
namespace w399838.w651187
open w581521 w693945
variable {R R' a b j x : ℕ} {F : ℕ → ℕ} {D : w063846}
theorem v083616 (h : a ≤ A j R) : a ≤ (x + 2) ^ A j R := h.trans (Nat.lt_pow_self (by omega)).le
theorem w705934 {c : ℕ} (h : a ≤ (x + 2) ^ c) (l : c ≤ b) : a ≤ (x + 2) ^ b := h.trans (Nat.pow_le_pow_right (by omega) l)
section
variable (w774495 : w524132 R)
include w774495
theorem v663444 (h : a ≤ w299695.E j R) (l : j ≤ 999 := by decide) : a ≤ A 3 R :=
  h.trans ((w299695.w716650 (lt_ack_right 5 R).le j).trans ((ack_le_ack (Nat.le_succ 5)
    (up (w693945.ad w774495 (j := 0) le_rfl (w220534 w774495 (by omega))) : _ ≤ A 2 R)).trans_eq w160126.symm))
theorem v451973 : x ≤ (x + 2) ^ A j R := (Nat.le_add_right x 2).trans (Nat.le_self_pow (Nat.ne_of_gt (w220534 w774495 (by decide))) _)
theorem w342685 (p : a ≤ (x + 2) ^ A j R) (q : b ≤ (x + 2) ^ A j R) : a + b ≤ (x + 2) ^ A (j + 1) R :=
  w705934 (c := A j R + 1) (by rw [pow_succ, mul_add]; omega) (w693945.ad w774495 le_rfl (w220534 w774495 (by decide)))
theorem w693447 (p : a ≤ (x + 2) ^ A j R) (q : b ≤ (x + 2) ^ A j R) : a * b ≤ (x + 2) ^ A (j + 1) R :=
  w705934 ((Nat.mul_le_mul p q).trans_eq (pow_add ..).symm) (w693945.ad w774495 le_rfl le_rfl)
theorem v729306 (p : a ≤ (x + 2) ^ A j R) (q : b ≤ A j R) : a ^ b ≤ (x + 2) ^ A (j + 1) R :=
  w705934 ((Nat.pow_le_pow_left p b).trans_eq (pow_mul ..).symm) (v665522 w774495 le_rfl q)
end
theorem w963061 (g : w265480 F) (R : ℕ) : R ≤ F R := (v381367 le_rfl).trans (g.le R)
theorem w180749 (g : w265480 F) (i R : ℕ) : R ≤ F^[i] R := Function.id_le_iterate_of_id_le (w963061 g) i R
theorem w283641 (g : w265480 F) (i R : ℕ) : A (9 * i) R ≤ F^[i] R := by
  induction i with
  | zero => exact le_rfl
  | succ i h => rw [Function.iterate_succ_apply', mul_add, add_comm, ← w400815]; exact (g.le _).trans (g.mono h)
theorem v651521 (g : w265480 F) {i : ℕ} (h : a ≤ A j (F^[i] R)) (l : j ≤ 450 := by decide) (l' : i ≤ 49 := by decide) : a ≤ w733626 F R :=
  (up h l).trans ((w283641 g 50 _).trans ((Function.iterate_add_apply F 50 i R).ge.trans
    (Function.monotone_iterate_of_id_le (w963061 g) (by omega) R)))
theorem w763140 {K β : Type} [Field K] [v405338 K β] {z : β} (h : w436018 K R z) (l : R ≤ R') : w436018 K R' z := fun i => w060607.w758391 (h i) l
theorem w999189 {σ τ : Type} {α : Matrix σ τ ℚ} (h : w599178 R α) (l : R ≤ R') : w599178 R' α := fun i k => w060607.w758391 (h i k) l
theorem w899648 (h : w224615 D R) (l : R ≤ R') : w224615 D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i k m => (h.2.1.2 i k m).trans (Nat.cast_le.2 l)⟩, w763140 h.2.2 l⟩
theorem w385090 (h : w224615 D R) : w693945.w117227 D R := ⟨h.2.1.1, fun i k m => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (h.2.1.2 i k m))⟩
theorem w895847 (h : w693945.w117227 D R) (l : R ≤ R') : w693945.w117227 D R' := ⟨h.1.trans l, fun i k m => (h.2 i k m).trans l⟩
theorem w050323 (h : w693945.w117227 D R) (i k) : |w825663 D.L ℤ i k| ≤ (D.n * (D.n * (R * R)) : ℕ) := by
  have c : ∀ i j k, |D.L.c i j k| ≤ R := fun i j k => (Int.natCast_natAbs _).symm.trans_le (by exact_mod_cast h.2 i j k)
  have s : ∀ (f : Fin D.n → ℤ) (x : ℕ), (∀ i, |f i| ≤ x) → |∑ i, f i| ≤ (D.n * x : ℕ) := fun f x p =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => p i).trans_eq (by simp))
  exact s _ _ fun a => s _ (R * R) fun b =>
    (abs_mul _ _).trans_le ((mul_le_mul (c ..) (c ..) (abs_nonneg _) (by positivity)).trans_eq (by simp))
theorem w039467 {z : ℂ} (h : w123946 R z) : IsIntegral ℚ z := let ⟨P, p0, _, _, w044465⟩ := h
  IsAlgebraic.isIntegral ⟨_, (Polynomial.map_ne_zero_iff (f := algebraMap ℤ ℚ) Int.cast_injective).2 p0,
    (Polynomial.aeval_map_algebraMap ℚ z P).trans w044465⟩
theorem w022519 {z : ℂ} (h : w123946 R z) : Module.finrank ℚ (IntermediateField.adjoin ℚ {z}) ≤ R := by
  rw [IntermediateField.adjoin.finrank (w039467 h)]
  obtain ⟨P, p0, pd, -, w044465⟩ := h
  exact (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℚ z ((Polynomial.map_ne_zero_iff (f := algebraMap ℤ ℚ)
    Int.cast_injective).2 p0) ((Polynomial.aeval_map_algebraMap ℚ z P).trans w044465))).trans (Polynomial.natDegree_map_le.trans pd)
theorem w718058 {q : ℚ} (h : w123946 R q) : q.den ≤ R ∧ |q.num| ≤ R := (K.v783589.w085240 R q (K.w891315.w174985 (Rat.castHom ℂ) h)).2.2.2.2.2.2 q rfl
theorem w029846 {q : ℚ} (h : w123946 R q) : ∃ m : ℤ, (m : ℚ) = R.factorial * q ∧ |m| ≤ (R.factorial * R : ℕ) := by
  obtain ⟨e, he⟩ := Nat.dvd_factorial q.den_pos (w718058 h).1
  refine ⟨e * q.num, by rw [he]; push_cast; rw [mul_right_comm, Rat.den_mul_eq_num, mul_comm], ?_⟩
  rw [abs_mul, Nat.abs_cast, Nat.cast_mul]
  exact mul_le_mul (Nat.cast_le.2 (he ▸ Nat.le_mul_of_pos_left e q.den_pos)) (w718058 h).2 (abs_nonneg _) (Nat.cast_nonneg _)
end w399838.w651187
