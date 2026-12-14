import P.M74642

namespace w403962.w233010.w854193
open w439130

private lemma w196487 (j : ℕ) (hj : 2 ≤ j) : 4 ≤ w100910 j ∧ 86 * j + 11 ≤ 11 *
    (2 * w100910 j + 5) := by
  unfold w100910
  omega

private lemma w610997 (j : ℕ) (hj : 2 ≤ j) : 16 ≤ depth j :=
  calc 16 = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ w100910 j := Nat.pow_le_pow_right (by norm_num) (w196487 j hj).1

private lemma w609022 (j : ℕ) : (v776834 j + 2) ^ 3 * (w649828 j + 1) ≤ size j := by
  unfold size w391297
  omega

theorem v929803 : w925924 := by
  intro j hj
  have hL := (w196487 j hj).2
  have hm := w610997 j hj
  have w240261 := w609022 j
  have hs : 289 ≤ (depth j + 1) ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold w551207 w649828 w179566 v791575 v776834
    generalize (depth j + 1) ^ 2 = s at hs ⊢
    generalize 2 * w100910 j + 5 = t at hL ⊢
    have key : j * (3092 * s + 1) ≤ 396 * s * t := by nlinarith
    nlinarith [key]
  · unfold v791575
    omega
  · have hr : 3 * v776834 j + 5 ≤ (v776834 j + 2) ^ 3 := by
      generalize v776834 j = r
      have h4 : 2 ^ 2 ≤ (r + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      calc 3 * r + 5 ≤ 2 ^ 2 * (r + 2) := by norm_num; omega
        _ ≤ (r + 2) ^ 2 * (r + 2) := Nat.mul_le_mul_right _ h4
        _ = (r + 2) ^ 3 := by ring
    have : (v776834 j + 2) ^ 3 ≤ (v776834 j + 2) ^ 3 * (w649828 j + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  · have hN : depth j + 1 ≤ w649828 j + 1 := by
      unfold w649828 v791575
      nlinarith
    have : w649828 j + 1 ≤ (v776834 j + 2) ^ 3 * (w649828 j + 1) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega

end w403962.w233010.w854193
