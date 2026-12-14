import P.M63639

namespace w439130.w078010

private theorem w549464 {a b : ℕ} (h : a ≤ b) : 2 ^ 2 ^ a ≤ 2 ^ 2 ^ b :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem w811752 (d n : ℕ) {L L' : ℕ} (h : L ≤ L') :
    w821661 d n L ≤ w821661 d n L' := by
  unfold w821661 w281435
  exact Nat.mul_le_mul_left _ (by omega)

private theorem w944593 (d n L : ℕ) : L < w821661 d n L := by
  unfold w821661 w281435
  calc L < L + 8 * (d + 3) + 1 := by omega
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)

private theorem w363474 (w878374 : w312853) (d L : ℕ) :
    (w903182 d L + 1) ^ (d + 1) ≤ 2 ^ 2 ^ (L + w694436 d) :=
  ((Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (w878374 d L)

private theorem w125551 (w855251 : w012988) (w878374 : w312853) (n d L : ℕ) :
    w057651 d n 0 L ≤ 2 ^ 2 ^ (L + w694436 d) := by
  have h : w057651 d n 0 L ≤ w903182 d L := by
    rw [w057651]
    exact w855251 d _ _ (w549464 (Nat.le_add_right L (8 * (d + 3))))
  calc w057651 d n 0 L ≤ w903182 d L + 2 := by omega
    _ ≤ (w903182 d L + 2) ^ (d + 3) := Nat.le_self_pow (by omega) _
    _ ≤ _ := w878374 d L

private theorem w039086 {a b c A s : ℕ} (ha : a ≤ 2 ^ 2 ^ A) (hb : b ≤ 2 ^ 2 ^ A)
    (hc : c ≤ 2 ^ 2 ^ (A + s + 2)) : a * b * c ≤ 2 ^ 2 ^ (A + (s + 1) + 2) := by
  have w105017 : 2 ^ A + 2 ^ A ≤ 2 ^ (A + s + 2) := by
    rw [← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hTop : 2 ^ (A + (s + 1) + 2) = 2 ^ (A + s + 2) + 2 ^ (A + s + 2) := by
    rw [show A + (s + 1) + 2 = A + s + 2 + 1 by omega, pow_succ]
    ring
  calc a * b * c ≤ 2 ^ 2 ^ A * 2 ^ 2 ^ A * 2 ^ 2 ^ (A + s + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
    _ = 2 ^ (2 ^ A + 2 ^ A + 2 ^ (A + s + 2)) := by rw [← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem w051541 : w355583 := by
  intro w855251 w878374 d n s
  induction s with
  | zero =>
    intro L
    have h := w944593 d n (L + (0 + 1) * w694436 d)
    exact (w125551 w855251 w878374 n d L).trans (w549464 (by omega))
  | succ s ih =>
    intro L
    have w099327 : L + w694436 d + (s + 1) * w694436 d = L + (s + 1 + 1) * w694436 d := by
      ring
    have w307059 := ih (L + w694436 d)
    rw [w099327] at w307059
    have w060308 : L + w694436 d ≤ L + (s + 1 + 1) * w694436 d := by nlinarith
    have w589554 := w944593 d n (L + (s + 1 + 1) * w694436 d)
    rw [w057651]
    exact w039086 (w549464 (w811752 d n (by omega)))
      ((w363474 w878374 d L).trans (w549464 (by omega))) w307059

end w439130.w078010
