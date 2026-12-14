import P.M95060
import P.M58304

set_option autoImplicit false
namespace w399838.B
open w299695 (w524132 E Le)
variable {B B' j k R : ℕ} {p q : ℚ}

theorem w583580 : w384056 B q ↔ ∃ (a : ℤ) (d : ℕ), a.natAbs ≤ B ∧ 0 < d ∧ d ≤ B ∧ q = a / d := by
  refine ⟨fun h => ⟨_, _, h.1, q.den_pos, h.2, q.num_div_den.symm⟩, ?_⟩
  rintro ⟨a, d, h1, d0, h2, rfl⟩
  rw [← Int.cast_natCast, ← Rat.divInt_eq_div]
  refine ⟨?_, (Nat.le_of_dvd d0 (Int.natCast_dvd_natCast.1 (Rat.den_dvd a d))).trans h2⟩
  obtain rfl | a0 := eq_or_ne a 0
  · simp
  · exact (Nat.le_of_dvd (Int.natAbs_pos.2 a0) (Int.natAbs_dvd_natAbs.2 (Rat.num_dvd a (by exact_mod_cast d0.ne')))).trans h1
theorem w942054 (h : w384056 B q) (l : B ≤ B') : w384056 B' q := ⟨h.1.trans l, h.2.trans l⟩
theorem w592996 {a : ℤ} (h : |a| ≤ B) (l : 0 < B) : w384056 B a := ⟨by rw [Int.abs_eq_natAbs] at h; exact_mod_cast h, l⟩
theorem w062816 (h : w384056 B q) : |q| ≤ B := by
  rw [← q.num_div_den, abs_div, Nat.abs_cast, ← Int.cast_abs, ← Nat.cast_natAbs]
  exact (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast q.den_pos)).trans (Nat.cast_le.2 h.1)
theorem w564385 (h : w384056 B p) (h' : w384056 B' q) : w384056 (B * B') (p * q) := by
  obtain ⟨a, d, a1, d0, d1, rfl⟩ := w583580.1 h
  obtain ⟨b, e, w747348, e0, e1, rfl⟩ := w583580.1 h'
  exact w583580.2 ⟨a * b, d * e, (Int.natAbs_mul a b).trans_le (Nat.mul_le_mul a1 w747348), by positivity, Nat.mul_le_mul d1 e1, by
    push_cast; rw [div_mul_div_comm]⟩
theorem w481605 (h : w384056 B p) (h' : w384056 B' q) : w384056 (B * B' + B * B') (p + q) := by
  obtain ⟨a, d, a1, d0, d1, rfl⟩ := w583580.1 h
  obtain ⟨b, e, w747348, e0, e1, rfl⟩ := w583580.1 h'
  refine w583580.2 ⟨a * e + d * b, d * e, (Int.natAbs_add_le _ _).trans ?_, by positivity,
    (Nat.mul_le_mul d1 e1).trans (Nat.le_add_right _ _), by push_cast; field_simp⟩
  rw [Int.natAbs_mul, Int.natAbs_mul]
  exact Nat.add_le_add (Nat.mul_le_mul a1 e1) (Nat.mul_le_mul d1 w747348)
theorem w517247 {ι : Type} {f : ι → ℚ} (s : Finset ι) (h : ∀ i, w384056 B (f i)) : w384056 ((B + B) ^ s.card) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, pow_succ', add_mul]
    exact w481605 (h a) ih
def w276613 (j R : ℕ) (q : ℚ) : Prop := ∃ B, w384056 B q ∧ Le j R B
def w023567 {a b : Type} (j R : ℕ) (A : Matrix a b ℚ) : Prop := ∀ x y, w276613 j R (A x y)
namespace w276613
theorem v570375 (h : w384056 B q) (l : B ≤ R) : w276613 j R q := ⟨B, h, .v570375 l⟩
theorem mono (h : w276613 j R q) (l : j ≤ k := by omega) : w276613 k R q := h.imp fun _ a => ⟨a.1, a.2.mono l⟩
theorem v651521 (b : w524132 R) (h : w276613 j R q) : w384056 (w299695.w731930 j R) q := h.elim fun _ a => w942054 a.1 (a.2 b)
theorem v791119 (b : w524132 R) (h : w276613 j (E k R) q) (l : j ≤ 99 := by omega) : w384056 (E (k + 1) R) q :=
  h.elim fun _ a => w942054 a.1 (w299695.v791119 b (a.2.mono l))
theorem mul (h : w276613 j R p) (h' : w276613 j R q) : w276613 (j + 1) R (p * q) :=
  let ⟨_, a, b⟩ := h; let ⟨_, a', b'⟩ := h'; ⟨_, w564385 a a', b.mul b'⟩
theorem add (h : w276613 j R p) (h' : w276613 j R q) : w276613 (j + 2) R (p + q) :=
  let ⟨_, a, b⟩ := h; let ⟨_, a', b'⟩ := h'; ⟨_, w481605 a a', (b.mul b').add (b.mul b')⟩
theorem v480196 (h : w276613 j R q) : w276613 j R (-q) := h.imp fun _ a => ⟨⟨by simpa using a.1.1, a.1.2⟩, a.2⟩
theorem v121055 (h : w276613 j R p) (h' : w276613 j R q) : w276613 (j + 2) R (p - q) := sub_eq_add_neg p q ▸ h.add h'.v480196
theorem v947633 (c : Prop) [Decidable c] (h : w276613 j R p) : w276613 j R (if c then p else 0) := by
  split_ifs
  exacts [h, ⟨1, ⟨by simp, by simp⟩, .v952775⟩]
theorem v122109 : w276613 j R 1 := ⟨1, ⟨by simp, by simp⟩, .v952775⟩
theorem v078602 {ι : Type} [Fintype ι] {f : ι → ℚ} (b : w524132 R) (c : Le j R (Fintype.card ι)) (h : ∀ i, w276613 j R (f i)) :
    w276613 (j + 3) R (∑ i, f i) := ⟨_, w517247 _ fun i => (h i).v651521 b, (Le.add (fun _ => le_rfl) fun _ => le_rfl).pow (c.mono (by omega))⟩
end w276613
namespace w023567
variable {a b c : Type} {A A' : Matrix a b ℚ}
theorem mono (h : w023567 j R A) (l : j ≤ k := by omega) : w023567 k R A := fun x y => (h x y).mono l
theorem add (h : w023567 j R A) (h' : w023567 j R A') : w023567 (j + 2) R (A + A') := fun x y => (h x y).add (h' x y)
theorem v121055 (h : w023567 j R A) (h' : w023567 j R A') : w023567 (j + 2) R (A - A') := fun x y => (h x y).v121055 (h' x y)
theorem smul (h : w276613 j R q) (h' : w023567 j R A) : w023567 (j + 1) R (q • A) := fun x y => h.mul (h' x y)
theorem v122109 [DecidableEq a] : w023567 j R (1 : Matrix a a ℚ) := fun _ _ => w276613.v947633 _ w276613.v122109
theorem mul [Fintype b] {C : Matrix b c ℚ} (g : w524132 R) (l : Fintype.card b ≤ R) (h : w023567 j R A) (h' : w023567 j R C) :
    w023567 (j + 4) R (A * C) := fun x y => w276613.v078602 g (.v570375 l) fun i => (h x i).mul (h' i y)
theorem v078602 {ι : Type} [Fintype ι] {f : ι → Matrix a b ℚ} (g : w524132 R) (l : Fintype.card ι ≤ R) (h : ∀ i, w023567 j R (f i)) :
    w023567 (j + 3) R (∑ i, f i) := fun x y => by rw [Matrix.sum_apply]; exact w276613.v078602 g (.v570375 l) fun i => h i x y
end w023567

end w399838.B
