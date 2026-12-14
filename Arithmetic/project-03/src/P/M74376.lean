module

public import P.M61141

@[expose] public section

namespace w357961.v810778.v900361
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure w991617 (c d a I z : ℕ) : Prop where
  two : 2 ≤ z
  load : ∀ α ≤ 2 ^ I, c ^ I * (α + 2) ≤ z
  arity : 2 ^ I ≤ z
  index : c * I * (d * 2) * z ≤ 2 ^ (a * I)
  cells : c ^ (I + 1) * (d * 2) * (z + z ^ c) ≤ 2 ^ (a * I)
  w797592 : c * 2 ^ I * z ≤ 2 ^ (a * I)
  tags : d * (d * 2) * z ≤ 2 ^ (a * I)
  last : c ^ I * (z + z ^ c) + 1 + d * (2 * z) + z ^ 2 ≤ 2 ^ (a * I)

lemma w035432 (c I : ℕ) : c ^ I ≤ 2 ^ (c * I) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

lemma v818318 {c d a I : ℕ} (hI : 1 ≤ I) (ha : (c + 3) * (2 * c + 2 * d + 20) ≤ a) :
    w991617 c d a I (2 ^ ((c + 3) * I)) := by
  obtain ⟨z, hz⟩ : ∃ z, z = 2 ^ ((c + 3) * I) := ⟨_, rfl⟩
  have e : (c + 3) * I = c * I + 3 * I := add_mul ..
  have w730209 : 2 ^ I ≤ z ^ 1 := by rw [pow_one, hz]; exact v638756 (by omega)
  have zc : c ^ I ≤ z ^ 1 := by rw [pow_one, hz]; exact (w035432 c I).trans (v638756 (by omega))
  have w020316 : 2 ≤ z := le_trans (v638756 hI : 2 ^ 1 ≤ _) (w730209.trans_eq (pow_one z))
  have : Fact (2 ≤ z) := ⟨w020316⟩
  have w476996 : z ≤ z ^ 1 := (pow_one z).ge
  have w174531 : I ≤ z ^ 1 := Nat.lt_two_pow_self.le.trans w730209
  have w084346 : d * 2 ≤ z ^ (d + 2) := w029762 (w138570 _) (w138570 _)
  have top : ∀ {t i}, t ≤ z ^ i → i ≤ 2 * c + 2 * d + 20 → t ≤ 2 ^ (a * I) := fun h h' =>
    (h.trans (w150855 h')).trans (by
      rw [hz, ← pow_mul, mul_right_comm]
      exact v638756 (Nat.mul_le_mul_right _ ha))
  rw [← hz]
  refine ⟨w020316, fun α hα => ?_, w730209.trans_eq (pow_one z), top (w029762 (w029762 (w029762 (w138570 c) w174531) w084346) w476996) (by omega),
    top (w029762 (w029762 (w029762 zc (w138570 c)) w084346) (w647501 w476996 le_rfl)) (by omega),
    top (w029762 (w029762 (w138570 c) w730209) w476996) (by omega), top (w029762 (w029762 (w138570 d) w084346) w476996) (by omega),
    top (w647501 (w647501 (w647501 (w029762 zc (w647501 w476996 le_rfl)) (w138570 1)) (w029762 (w138570 d) (w029762 (w138570 2) w476996))) le_rfl)
      (by omega)⟩
  rw [hz, e, pow_add]
  refine Nat.mul_le_mul (w035432 c I) (le_trans ?_ (v638756 (by omega : I + 2 ≤ _)))
  have : 0 < 2 ^ I := by positivity
  rw [pow_add]
  omega

lemma w654594 {c f a I α y T' : ℕ} (ha : c + f ≤ a) (hα : 3 ≤ α) (hy : 1 ≤ y) (h : α ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T') :
    ∃ s, T' = s + f * I ∧ c ^ I * (2 * α * y) < 2 ^ s := by
  have h0 : 0 < α ^ 2 * y := by positivity
  have t1 : α ^ 2 * y * 2 ^ (c * I + f * I) ≤ 2 ^ T' :=
    (Nat.mul_le_mul_left _ (v638756 (by rw [← add_mul]; exact Nat.mul_le_mul_right _ ha))).trans h
  obtain ⟨s, rfl⟩ : ∃ s, T' = s + f * I := Nat.exists_eq_add_of_le' (le_of_add_le_right
    ((Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_left _ h0).trans t1)))
  rw [pow_add 2, pow_add 2 s, ← mul_assoc, Nat.mul_le_mul_right_iff (by positivity)] at t1
  refine ⟨s, rfl, lt_of_lt_of_le ?_ t1⟩
  rw [mul_comm]
  exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by nlinarith) hy) (w035432 c I)
    (by positivity)

end
end w357961.v810778.v900361
