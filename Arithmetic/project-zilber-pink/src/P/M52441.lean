import P.M03282

namespace w439130.E.w178017
open w439130.E

theorem w723984 (n : ℕ) : w634755 2000 n ≤ 2 ^ 110 * (2 ^ n) ^ 24 := by
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 2 ^ n := ⟨_, rfl⟩
  rw [← hA]
  have hnA : n < A := hA ▸ Nat.lt_two_pow_self (n := n)
  have hA1 : 1 ≤ A := hA ▸ Nat.one_le_two_pow
  have hle : ∀ i j : ℕ, i ≤ j → A ^ i ≤ A ^ j := fun i j h => Nat.pow_le_pow_right hA1 h
  have hm : w487940 2000 n ≤ 2001 * A := by
    unfold w487940
    exact max_le (max_le (by omega) (by omega)) (by omega)
  have w603056 : 1755 ^ n ≤ A ^ 11 := by
    calc 1755 ^ n ≤ 2048 ^ n := Nat.pow_le_pow_left (by norm_num) n
      _ = A ^ 11 := by
        rw [hA, show (2048 : ℕ) = 2 ^ 11 by norm_num, ← pow_mul, ← pow_mul, Nat.mul_comm]
  have w970436 : A ^ 1 ≤ A ^ 11 := hle 1 11 (by norm_num)
  have w302917 : A ^ 0 ≤ A ^ 11 := hle 0 11 (by norm_num)
  rw [pow_one] at w970436
  rw [pow_zero] at w302917
  have hb : w188202 2000 n ≤ 2023 * A ^ 11 := by
    unfold w188202
    omega
  have hc : w333408 n = 1729 * A := by unfold w333408; rw [hA]
  have hbc : w188202 2000 n * w333408 n ≤ 3497767 * A ^ 12 := by
    calc w188202 2000 n * w333408 n ≤ (2023 * A ^ 11) * (1729 * A) := Nat.mul_le_mul hb hc.le
      _ = 3497767 * A ^ 12 := by ring
  have w023742 : A ^ 1 ≤ A ^ 12 := hle 1 12 (by norm_num)
  have w903376 : A ^ 11 ≤ A ^ 12 := hle 11 12 (by norm_num)
  have w928704 : A ^ 0 ≤ A ^ 12 := hle 0 12 (by norm_num)
  rw [pow_one] at w023742
  rw [pow_zero] at w928704
  have hC : w355463 2000 n ≤ 3497767 * A ^ 12 := by
    unfold w355463
    exact max_le hbc (by omega)
  have hK : w468998 2000 n ≤ 7016064 * A ^ 12 := by
    unfold w468998
    omega
  have hK2 : w468998 2000 n ^ 2 ≤ 7016064 ^ 2 * A ^ 24 := by
    calc w468998 2000 n ^ 2 ≤ (7016064 * A ^ 12) ^ 2 := Nat.pow_le_pow_left hK 2
      _ = 7016064 ^ 2 * A ^ 24 := by ring
  have hm1 : w487940 2000 n + 1 ≤ 2002 * A := by omega
  have w078760 : (w487940 2000 n + 1) ^ 3 ≤ 2002 ^ 3 * A ^ 3 := by
    calc (w487940 2000 n + 1) ^ 3 ≤ (2002 * A) ^ 3 := Nat.pow_le_pow_left hm1 3
      _ = 2002 ^ 3 * A ^ 3 := by ring
  have w002634 : A ^ 1 ≤ A ^ 24 := hle 1 24 (by norm_num)
  have w101057 : A ^ 3 ≤ A ^ 24 := hle 3 24 (by norm_num)
  have w463324 : A ^ 12 ≤ A ^ 24 := hle 12 24 (by norm_num)
  have w473292 : A ^ 0 ≤ A ^ 24 := hle 0 24 (by norm_num)
  rw [pow_one] at w002634
  rw [pow_zero] at w473292
  unfold w634755
  norm_num at hK2 w078760 ⊢
  omega

theorem w072660 : w849034 := by
  intro n m hnm
  unfold w756613 w933082
  have h2 : 2 * w634755 2000 n ≤ 2 ^ (100000 * m + 100000) := by
    have hr := w723984 n
    calc 2 * w634755 2000 n ≤ 2 * (2 ^ 110 * (2 ^ n) ^ 24) := Nat.mul_le_mul_left 2 hr
      _ = 2 ^ (24 * n + 111) := by
        rw [← pow_mul, pow_add, Nat.mul_comm n 24]
        ring
      _ ≤ 2 ^ (100000 * m + 100000) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 3 ^ w634755 2000 n ≤ 4 ^ w634755 2000 n := Nat.pow_le_pow_left (by norm_num) _
    _ = 2 ^ (2 * w634755 2000 n) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ 2 ^ (100000 * m + 100000) := Nat.pow_le_pow_right (by norm_num) h2

end w439130.E.w178017
