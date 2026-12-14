module
public import P.M65462

@[expose] public section

namespace w439130.w409989.w451509

namespace w436362

theorem w138850 (a b k n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : 1 ≤ k) (hn : n ≤ 2 * k) :
    2 * a * b ^ n ≤ (2 * a * b ^ 2) ^ k := by
  rw [mul_pow, ← pow_mul]
  apply Nat.mul_le_mul
  · calc 2 * a = (2 * a) ^ 1 := (pow_one _).symm
      _ ≤ (2 * a) ^ k := Nat.pow_le_pow_right (by omega) hk
  · exact Nat.pow_le_pow_right hb (by omega)

end w436362

open w436362 in
theorem w830351 : w436362 := by
  intro A B n hA hB hn
  set h := n / 2 with hh
  have w347809 : 1 ≤ B ^ 2 := Nat.one_le_pow _ _ hB
  have hc : 1 ≤ A * B ^ 2 := Nat.mul_le_mul hA w347809
  have hn' : 4 * (A * B ^ 2) ≤ n := by rw [← mul_assoc]; exact hn
  clear hn
  have w812592 : 1 ≤ A * B ^ n := Nat.mul_le_mul hA (Nat.one_le_pow _ _ hB)
  have w420040 : 2 * A * B ^ 2 ≤ h + 1 := by
    have e2 : 2 * A * B ^ 2 = 2 * (A * B ^ 2) := by ring
    rw [e2]
    omega
  have hk : 1 ≤ n - h := by omega
  have w053627 : n ≤ 2 * (n - h) := by omega
  have hsum : h + (n - h) = n := by omega
  have hfac : h.factorial * (h + 1) ^ (n - h) ≤ n.factorial := by
    have key : h.factorial * (h + 1) ^ (n - h) ≤ (h + (n - h)).factorial :=
      Nat.factorial_mul_pow_le_factorial
    rwa [hsum] at key
  have w462571 : (2 * A * B ^ 2) ^ (n - h) ≤ (h + 1) ^ (n - h) := Nat.pow_le_pow_left w420040 _
  have w137697 := w138850 A B (n - h) n hA hB hk w053627
  have hf1 : (h + 1) ^ (n - h) ≤ h.factorial * (h + 1) ^ (n - h) :=
    Nat.le_mul_of_pos_left _ (Nat.factorial_pos h)
  have : 2 * A * B ^ n = 2 * (A * B ^ n) := by ring
  omega

end w439130.w409989.w451509
