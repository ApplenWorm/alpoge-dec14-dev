import Mathlib

set_option autoImplicit false
namespace w399838.w607228
open Finset Function

variable {V : Type} [AddCommGroup V] [Module ℚ V]
theorem rel (n : ℕ) : ∀ (B : ℕ) (l : Fin n → V), ∃ ν : Fin n → ℤ, (∀ a, |ν a| ≤ ((2 * B + 2) ^ 4 ^ n : ℕ)) ∧
    ∀ z : Fin n → ℤ, (∀ a, |z a| ≤ B) → (∑ a, z a • l a = 0 ↔ ∑ a, z a * ν a = 0) := by
  induction n with
  | zero => exact fun B l => ⟨0, finZeroElim, fun _ _ => by simp⟩
  | succ n ih =>
    intro B l
    obtain ⟨ν, b, h⟩ := ih (2 * B * B) fun a => l a.succ
    have k : (n + 1) * (B + 1) * (2 * (2 * B * B) + 2) ^ 4 ^ n ≤ (2 * B + 2) ^ 4 ^ (n + 1) := by
      have a1 : n + 1 ≤ (2 * B + 2) ^ 4 ^ n := (Nat.lt_pow_self (by omega)).trans (Nat.lt_pow_self (by omega))
      have a2 : B + 1 ≤ (2 * B + 2) ^ 4 ^ n := le_trans (by omega) (Nat.le_self_pow (by positivity) _)
      have a3 := Nat.pow_le_pow_left (show 2 * (2 * B * B) + 2 ≤ (2 * B + 2) * (2 * B + 2) by nlinarith) (4 ^ n)
      refine (Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3).trans_eq ?_
      rw [mul_pow, pow_succ 4, pow_mul]; ring
    have w456038 := Nat.one_le_pow (4 ^ n) _ (show 0 < 2 * (2 * B * B) + 2 by omega)
    generalize (2 * (2 * B * B) + 2) ^ 4 ^ n = K, (2 * B + 2) ^ 4 ^ (n + 1) = L at b k w456038 ⊢
    have m : ∀ {x y : ℤ} {p q : ℕ}, |x| ≤ p → |y| ≤ q → |x * y| ≤ p * q := fun u v =>
      (abs_mul _ _).trans_le (mul_le_mul u v (abs_nonneg _) (Nat.cast_nonneg _))
    have s : ∀ y : Fin (n + 1) → ℤ, (∀ a, |y a| ≤ B) → |∑ a, y a.succ * ν a| ≤ n * (B * K) := fun y u =>
      (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun a _ => m (u _) (b a)).trans_eq (by simp))
    have w475049 : (n : ℤ) * (B * K) + B * K + K ≤ L := by exact_mod_cast le_trans (by nlinarith [Nat.zero_le (n * K)]) k
    have p1 : (0 : ℤ) ≤ B * K := by positivity
    have p2 : (0 : ℤ) ≤ n * (B * K) := by positivity
    simp only [Fin.sum_univ_succ]
    by_cases c : ∃ z : Fin (n + 1) → ℤ, (∀ a, |z a| ≤ B) ∧ z 0 ≠ 0 ∧ z 0 • l 0 + ∑ a : Fin n, z a.succ • l a.succ = 0
    · obtain ⟨z, u, z0, e⟩ := c
      refine ⟨Fin.cons (-∑ a, z a.succ * ν a) fun a => z 0 * ν a, Fin.cases ((abs_neg _).trans_le ((s z u).trans (by omega)))
        fun a => (m (u 0) (b a)).trans (by omega), fun y v => ?_⟩
      have := h (fun a => z 0 * y a.succ - y 0 * z a.succ) fun a => (abs_sub _ _).trans
        ((add_le_add (m (u 0) (v _)) (m (v 0) (u _))).trans_eq (by push_cast; ring))
      simp only [sub_smul, sub_mul, sum_sub_distrib, mul_smul, mul_assoc, ← smul_sum, ← mul_sum] at this
      simp only [Fin.cons_zero, Fin.cons_succ, mul_left_comm _ (z 0), ← mul_sum]
      rw [mul_neg, neg_add_eq_sub, ← this, eq_neg_of_add_eq_zero_right e, smul_neg, sub_neg_eq_add, smul_comm (y 0), ← smul_add,
        ← Int.cast_smul_eq_zsmul ℚ (z 0), smul_eq_zero_iff_right (Int.cast_ne_zero.2 z0), add_comm]
    · refine ⟨Fin.cons (n * (B * K) + 1) ν, Fin.cases ((abs_of_nonneg (add_nonneg p2 zero_le_one)).trans_le (by omega))
        fun a => (b a).trans (by omega), fun y v => ?_⟩
      simp only [Fin.cons_zero, Fin.cons_succ]
      by_cases w253539 : y 0 = 0
      · rw [w253539, zero_smul, zero_mul, zero_add, zero_add]
        exact h _ fun a => (v _).trans (Int.ofNat_le.2 (by nlinarith [Nat.le_mul_self B]))
      · refine iff_of_false (fun e => c ⟨y, v, w253539, e⟩) fun e => ?_
        have := s y v
        rw [eq_neg_of_add_eq_zero_right e, abs_neg, abs_mul, abs_of_nonneg (add_nonneg p2 zero_le_one)] at this
        nlinarith [Int.one_le_abs w253539]
def K (n : ℕ) : ℕ := 8 ^ 4 ^ n
theorem w881442 {n : ℕ} {ι : Type} [Fintype ι] (c : Fintype.card ι ≤ n) (l : ι → V) : ∃ ν : ι → ℤ, (∀ a, |ν a| ≤ K n) ∧
    (∀ a b d, l a + l b = l d ↔ ν a + ν b = ν d) ∧ ∀ a b, l a = l b ↔ ν a = ν b := by
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le (c.trans_eq (Fintype.card_fin n).symm)
  obtain ⟨ν, b, h⟩ := rel n 3 (extend e l 0)
  refine ⟨ν ∘ e, fun a => b _, fun a b d => ?_, fun a b => ?_⟩
  · have := h (fun x => (if x = e a then 1 else 0) + (if x = e b then 1 else 0) - if x = e d then 1 else 0) fun x => by
      split_ifs <;> norm_num
    simpa [add_smul, sub_smul, add_mul, sub_mul, sum_add_distrib, e.injective.extend_apply, sub_eq_zero] using this
  · have := h (fun x => (if x = e a then 1 else 0) - if x = e b then 1 else 0) fun x => by split_ifs <;> norm_num
    simpa [sub_smul, sub_mul, e.injective.extend_apply, sub_eq_zero] using this
theorem w427780 (n : ℕ) (w : Fin n → ℤ) : ∃ w' : Fin n → ℤ, (∀ a, |w' a| ≤ K n) ∧ ∀ a b d, w a + w b = w d ↔ w' a + w' b = w' d :=
  (w881442 (Fintype.card_fin n).le fun a => (w a : ℚ)).imp fun _ h => ⟨h.1, fun a b d => Iff.trans (by norm_cast) (h.2.1 a b d)⟩
theorem w636971 (k : ℕ) (ι : Type) [Fintype ι] (c : Fintype.card ι ≤ k) (x : ι → ℂ) (i j) (h : x i ≠ x j) :
    ∃ v : ι → ℤ, (∀ a, |v a| ≤ K k) ∧ (∀ a b c, x a + x b = x c → v a + v b = v c) ∧ v i ≠ v j :=
  (w881442 c x).imp fun _ u => ⟨u.1, fun a b d => (u.2.1 a b d).1, mt (u.2.2 i j).2 h⟩
theorem w440808 (k : ℕ) (S : Finset ℂ) (c : S.card ≤ k) : ∃ w : ℂ → ℤ, (∀ b, w b ∈ Icc (-K k : ℤ) (K k)) ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + b = c ↔ w a + w b = w c := by
  classical
  obtain ⟨ν, b, q, -⟩ := w881442 ((Fintype.card_coe S).trans_le c) Subtype.val
  refine ⟨fun a => if h : a ∈ S then ν ⟨a, h⟩ else 0, fun a => mem_Icc.2 (abs_le.1 ?_), fun x u y v z w => ?_⟩
  · beta_reduce
    split_ifs
    exacts [b _, Nat.cast_nonneg _]
  · simpa only [u, v, w, dite_true] using q ⟨x, u⟩ ⟨y, v⟩ ⟨z, w⟩
theorem w837570 (n : ℕ) (R V : Type) [Fintype R] [AddCommGroup V] [Module ℚ V] (r : R → R → R → Prop) (l : R → V)
    (k : Fintype.card R ≤ n) (i : Injective l) (a : ∀ a b d, r a b d → l d = l a + l b) :
    ∃ ν : R → Fin (4 * K n + 1), Injective ν ∧ ∀ a b d, r a b d → ν d + 2 * K n = ν a + ν b := by
  obtain ⟨ν, b, q, q'⟩ := w881442 k l
  simp only [abs_le] at b
  refine ⟨fun x => ⟨(ν x + 2 * K n).toNat, by have := b x; omega⟩, fun x y h => i ((q' x y).2 ?_), fun x y z h => ?_⟩
  · have := b x; have := b y; have := congrArg Fin.val h
    simp only at *; omega
  · have := b x; have := b y; have := b z; have := (q x y z).1 (a x y z h).symm
    simp only at *; omega

end w399838.w607228
