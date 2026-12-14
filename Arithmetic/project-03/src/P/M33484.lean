import P.M47429
import P.M48751

namespace w439130.V.w121505
open w351061 (w719260)

namespace w862641

theorem w652677 (a β : ℕ) : Nat.log 2 (w252182 a β) = (a + 11) ^ 163 * (β + 1) :=
  Nat.log_pow (by norm_num) _

theorem w192531 (a β : ℕ) :
    w442725 a β = 2 ^ (4096 * ((a + 11) ^ 163 * (β + 1) + 6)) := by
  rw [w442725, w314825, w652677, ← pow_mul]
  generalize (a + 11) ^ 163 * (β + 1) = R
  rw [show 32 ^ (0 + 2) * (R + 6) * 4 = 4096 * (R + 6) by ring]

theorem w875295 (l : ℕ) : w353121 (2 ^ l) 9 ≤ 2 ^ (9 * (l + 11)) := by
  have h : 1000 * (2 ^ l + 1) ≤ 2 ^ (l + 11) := by
    have h1 := Nat.one_le_two_pow (n := l)
    have h2 : (2 : ℕ) ^ 11 = 2048 := by norm_num
    rw [pow_add, h2]
    omega
  rw [w353121, mul_comm 9, pow_mul]
  exact Nat.pow_le_pow_left h 9

theorem v468783 (hM : w967228) (a β : ℕ) :
    depth a β ≤ 2 ^ (9 * (4096 * ((a + 11) ^ 163 * (β + 1) + 6) + 11) +
      (100 * (a ^ 2 + 2)) ^ (10 * (a ^ 2 + 2)) * (4096 * ((a + 11) ^ 163 * (β + 1) + 6) + 3)) := by
  rw [depth, w192531, pow_add]
  refine Nat.mul_le_mul (w875295 _) ?_
  have h := hM.2 (a ^ 2 + 1) (2 ^ (4096 * ((a + 11) ^ 163 * (β + 1) + 6)))
  rwa [Nat.log_pow (by norm_num), show a ^ 2 + 1 + 1 = a ^ 2 + 2 by ring] at h

theorem w847659 (a : ℕ) :
    24 + (a + 5) * 652 + ((2 * a + 10) * (10 * (a ^ 2 + 2)) + 4) + (2 * a + 3) < 10 ^ 4 * (a + 1) ^ 3 := by
  nlinarith [Nat.zero_le (a ^ 3), Nat.zero_le (a ^ 2)]

theorem w519061 (a : ℕ) :
    2 ^ 24 * (a + 11) ^ 652 * ((100 * (a ^ 2 + 2)) ^ (10 * (a ^ 2 + 2)) + 10) * (2 * a ^ 2 + 2) <
      2 ^ (10 ^ 4 * (a + 1) ^ 3) := by
  have hx : a + 1 < 2 ^ (a + 1) := Nat.lt_two_pow_self
  have w574061 : 2 ^ (a + 5) = 2 ^ (a + 1) * 16 := by ring
  have w931234 : 2 ^ (2 * a + 10) = 2 ^ (a + 1) * 2 ^ (a + 1) * 256 := by ring
  have w694113 : 2 ^ (2 * a + 3) = 2 ^ (a + 1) * 2 ^ (a + 1) * 2 := by ring
  have h1 : a + 11 ≤ 2 ^ (a + 5) := by rw [w574061]; omega
  have h2 : 100 * (a ^ 2 + 2) ≤ 2 ^ (2 * a + 10) := by
    rw [w931234]
    generalize 2 ^ (a + 1) = x at hx ⊢
    nlinarith [Nat.mul_le_mul hx.le hx.le]
  have h3 : 2 * a ^ 2 + 2 ≤ 2 ^ (2 * a + 3) := by
    rw [w694113]
    generalize 2 ^ (a + 1) = x at hx ⊢
    nlinarith [Nat.mul_le_mul hx.le hx.le]
  have h4 : (100 * (a ^ 2 + 2)) ^ (10 * (a ^ 2 + 2)) ≤ 2 ^ ((2 * a + 10) * (10 * (a ^ 2 + 2))) := by
    rw [pow_mul 2]; exact Nat.pow_le_pow_left h2 _
  have h5 : (100 * (a ^ 2 + 2)) ^ (10 * (a ^ 2 + 2)) + 10 ≤
      2 ^ ((2 * a + 10) * (10 * (a ^ 2 + 2)) + 4) := by
    have w911673 := Nat.one_le_two_pow (n := (2 * a + 10) * (10 * (a ^ 2 + 2)))
    have h7 : (2 : ℕ) ^ 4 = 16 := by norm_num
    rw [pow_add, h7]
    omega
  have w376869 : (a + 11) ^ 652 ≤ 2 ^ ((a + 5) * 652) := by
    rw [pow_mul]; gcongr
  calc 2 ^ 24 * (a + 11) ^ 652 * ((100 * (a ^ 2 + 2)) ^ (10 * (a ^ 2 + 2)) + 10) * (2 * a ^ 2 + 2)
      ≤ 2 ^ 24 * 2 ^ ((a + 5) * 652) * 2 ^ ((2 * a + 10) * (10 * (a ^ 2 + 2)) + 4) * 2 ^ (2 * a + 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ w376869) h5) h3
    _ = 2 ^ (24 + (a + 5) * 652 + ((2 * a + 10) * (10 * (a ^ 2 + 2)) + 4) + (2 * a + 3)) := by
        rw [← pow_add, ← pow_add, ← pow_add]
    _ < 2 ^ (10 ^ 4 * (a + 1) ^ 3) := Nat.pow_lt_pow_right (by norm_num) (w847659 a)

theorem w543458 {R l M q A c B : ℕ} (hR : 1 ≤ R) (hl : l = 4096 * (R + 6)) (hq : 1 ≤ q)
    (hA : R ≤ A * c) (hB : 2 ^ 24 * A * (M + 10) * q < B) (hc : 1 ≤ c) :
    (9 * (l + 11) + M * (l + 3)) * q + l < B * c := by
  have e2 : l ≤ q * (l + 11) := by nlinarith
  have w694113 : M * (l + 3) * q ≤ M * (l + 11) * q := by gcongr; norm_num
  have w033666 : l + 11 ≤ 2 ^ 24 * (A * c) := by
    generalize A * c = y at hA
    omega
  calc (9 * (l + 11) + M * (l + 3)) * q + l
      ≤ (M + 10) * q * (l + 11) := by nlinarith
    _ ≤ (M + 10) * q * (2 ^ 24 * (A * c)) := Nat.mul_le_mul_left _ w033666
    _ = 2 ^ 24 * A * (M + 10) * q * c := by ring
    _ < B * c := Nat.mul_lt_mul_of_pos_right hB hc

theorem w664661 (a β : ℕ) :
    (9 * (4096 * ((a + 11) ^ 163 * (β + 1) + 6) + 11) +
      (100 * (a ^ 2 + 2)) ^ (10 * (a ^ 2 + 2)) * (4096 * ((a + 11) ^ 163 * (β + 1) + 6) + 3)) *
        (2 * a ^ 2 + 2) + 4096 * ((a + 11) ^ 163 * (β + 1) + 6) <
      2 ^ (10 ^ 4 * (a + 1) ^ 3) * (β + 1) := by
  have hR : 1 ≤ (a + 11) ^ 163 * (β + 1) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (by omega))
  have hA : (a + 11) ^ 163 * (β + 1) ≤ (a + 11) ^ 652 * (β + 1) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by norm_num))
  exact w543458 hR rfl (by omega) hA (w519061 a) (Nat.succ_pos β)

theorem w155932 (hM : w967228) (a β : ℕ) :
    w384430 a β < 2 ^ (2 ^ (10 ^ 4 * (a + 1) ^ 3) * (β + 1)) := by
  calc w384430 a β
      ≤ (2 ^ (9 * (4096 * ((a + 11) ^ 163 * (β + 1) + 6) + 11) +
          (100 * (a ^ 2 + 2)) ^ (10 * (a ^ 2 + 2)) * (4096 * ((a + 11) ^ 163 * (β + 1) + 6) + 3)))
            ^ (2 * a ^ 2 + 2) * 2 ^ (4096 * ((a + 11) ^ 163 * (β + 1) + 6)) := by
        rw [w384430, w192531]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (v468783 hM a β) _)
    _ < 2 ^ (2 ^ (10 ^ 4 * (a + 1) ^ 3) * (β + 1)) := by
        rw [← pow_mul, ← pow_add]
        exact Nat.pow_lt_pow_right (by norm_num) (w664661 a β)

theorem w371514 (hM : w967228) (a β : ℕ) : (a + 11) ^ 163 * (β + 1) < w384430 a β := by
  have hpos : 0 < depth a β :=
    Nat.mul_pos (w216371 _ _) (hM.1 _ _ _ _ le_rfl le_rfl).2.2.2.2.1
  have hR : ∀ R : ℕ, R ≤ 4096 * (R + 6) := fun R => by nlinarith
  calc (a + 11) ^ 163 * (β + 1) ≤ 4096 * ((a + 11) ^ 163 * (β + 1) + 6) := hR _
    _ < w442725 a β := by rw [w192531]; exact Nat.lt_two_pow_self
    _ ≤ w384430 a β := by
        rw [w384430]; exact Nat.le_mul_of_pos_left _ (pow_pos hpos _)

theorem w785592 {R L T : ℕ} (w333706 : R < L) (w420806 : L < 2 ^ T) : 2 ^ R * (1 + 2 ^ size L) ≤ w719260 4 T := by
  have hRs : R + 1 ≤ size L := w333706.trans_le (v986156 L)
  have hs : 1 + 2 ^ size L ≤ 2 ^ (size L + 1) := by
    have := Nat.one_le_two_pow (n := size L); rw [pow_succ]; omega
  have h2s : size L + size L = 2 ^ (2 ^ L + 1) := by rw [size, pow_succ]; ring
  have w831488 : 2 ^ L + 1 ≤ 2 ^ 2 ^ T :=
    calc 2 ^ L + 1 ≤ 2 ^ (L + 1) := by
          have := Nat.one_le_two_pow (n := L); rw [pow_succ]; omega
      _ ≤ 2 ^ 2 ^ T := Nat.pow_le_pow_right (by norm_num) w420806
  calc 2 ^ R * (1 + 2 ^ size L) ≤ 2 ^ R * 2 ^ (size L + 1) := Nat.mul_le_mul_left _ hs
    _ = 2 ^ (R + 1 + size L) := by rw [← pow_add, add_comm (size L) 1, ← add_assoc]
    _ ≤ 2 ^ (size L + size L) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 2 ^ 2 ^ (2 ^ L + 1) := by rw [h2s]
    _ ≤ 2 ^ 2 ^ 2 ^ 2 ^ T :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) w831488)
    _ = w719260 4 T := rfl

end w862641

open w862641 in
theorem w539073 : w862641 := by
  intro hM a β
  have w420806 := w155932 hM a β
  have w333706 := w371514 hM a β
  rw [w252182, w160121]
  exact w785592 w333706 w420806

end w439130.V.w121505
