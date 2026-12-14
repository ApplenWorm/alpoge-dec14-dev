import P.M74642

namespace w403962.w233010.w854193
open w439130

private lemma w474646 {j : ℕ} (hj : 2 ≤ j) :
    6 ≤ w100910 j ∧ w100910 j + 2 ≤ 4 * j ∧ j ≤ w100910 j := by
  unfold w100910; omega

private lemma w096107 (L : ℕ) : 2 * L + 5 ≤ 2 ^ (L + 3) := by
  have h := Nat.lt_two_pow_self (n := L)
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  rw [pow_add]; omega

private lemma v498324 (L : ℕ) :
    2 * (10 * (40 * (2 ^ L + 1) ^ 2) * (2 * L + 5)) + 77 * (40 * (2 ^ L + 1) ^ 2) ≤ 2 ^
        (3 * L + 16) := by
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hU : 40 * (2 ^ L + 1) ^ 2 ≤ 2 ^ (2 * L + 8) := by
    have : 2 ^ L + 1 ≤ 2 ^ (L + 1) := by rw [pow_succ]; omega
    calc 40 * (2 ^ L + 1) ^ 2 ≤ 2 ^ 6 * (2 ^ (L + 1)) ^ 2 := by gcongr; norm_num
      _ = 2 ^ (2 * L + 8) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hA : 20 * (2 * L + 5) + 77 ≤ 2 ^ (L + 8) := by
    have := w096107 L
    rw [pow_add] at this ⊢; omega
  calc 2 * (10 * (40 * (2 ^ L + 1) ^ 2) * (2 * L + 5)) + 77 * (40 * (2 ^ L + 1) ^ 2)
      = 40 * (2 ^ L + 1) ^ 2 * (20 * (2 * L + 5) + 77) := by ring
    _ ≤ 2 ^ (2 * L + 8) * 2 ^ (L + 8) := Nat.mul_le_mul hU hA
    _ = 2 ^ (3 * L + 16) := by rw [← pow_add]; ring_nf

private lemma w672256 (L N : ℕ) (hN : N ≤ 2 ^ (3 * L + 16)) :
    w846084.w858573 2 (2 ^ L) N ≤ 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1)) := by
  unfold w846084.w858573
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ (3 * L + 16) := Nat.one_le_two_pow
  have e1 : 2 ^ (3 * L + 17) = 2 * 2 ^ (3 * L + 16) := by ring
  have e2 : 2 ^ (L + 3) = 8 * 2 ^ L := by ring
  have w694113 : 2 * 2 ^ L = 2 ^ (L + 1) := by ring
  have hN1 : N + 1 ≤ 2 ^ (3 * L + 17) := by omega
  have ha : 2 * (2 ^ L + 1) + 2 ≤ 2 ^ (L + 3) := by omega
  have hf : (2 * 2 ^ L).factorial ≤ 2 ^ ((L + 1) * (2 * 2 ^ L)) := by
    calc (2 * 2 ^ L).factorial ≤ (2 * 2 ^ L) ^ (2 * 2 ^ L) := Nat.factorial_le_pow _
      _ = 2 ^ ((L + 1) * (2 * 2 ^ L)) := by rw [pow_mul 2 (L + 1), ← w694113]
  have hp : (N + 1) ^ (2 * 2 ^ L) ≤ (2 ^ (3 * L + 17)) ^ (2 * 2 ^ L) := Nat.pow_le_pow_left hN1 _
  calc (2 * (2 ^ L + 1) + 2) * N * (2 * 2 ^ L).factorial * (N + 1) ^ (2 * 2 ^ L)
      ≤ 2 ^ (L + 3) * 2 ^ (3 * L + 16) * 2 ^ ((L + 1) * (2 * 2 ^ L)) * (2 ^ (3 * L + 17)) ^
          (2 * 2 ^ L) := by
        gcongr
    _ = 2 ^ (L + 3 + (3 * L + 16) + (L + 1) * (2 * 2 ^ L) + (3 * L + 17) * (2 * 2 ^ L)) := by
        rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1)) := Nat.pow_le_pow_right
        (by norm_num) (by ring_nf; omega)

theorem w336478 : w771819 := by
  intro j hj
  obtain ⟨w911673, h4, w005394⟩ := w474646 hj
  have hN := v498324 (w100910 j)
  have hs : size j = (600 * j + 2) ^ 3 * (2 * (10 * (40 * (2 ^ w100910 j + 1) ^ 2) *
      (2 * w100910 j + 5)) +
      77 * (40 * (2 ^ w100910 j + 1) ^ 2) + 1) + 4 * w846084.w858573 2 (2 ^ w100910 j)
      (2 * (10 * (40 * (2 ^ w100910 j + 1) ^ 2) * (2 * w100910 j + 5)) + 77 *
          (40 * (2 ^ w100910 j + 1) ^ 2)) + 2 :=
    rfl
  rw [hs, show depth j = 2 ^ w100910 j from rfl]
  generalize 2 * (10 * (40 * (2 ^ w100910 j + 1) ^ 2) * (2 * w100910 j + 5)) +
    77 * (40 * (2 ^ w100910 j + 1) ^ 2) = N at hN ⊢
  generalize w100910 j = L at *
  have hκ := w672256 L N hN
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have w788170 : L < 2 ^ L := Nat.lt_two_pow_self
  have e1 : 2 ^ (3 * L + 17) = 2 * 2 ^ (3 * L + 16) := by ring
  have e2 : 2 ^ (L + 10) = 1024 * 2 ^ L := by ring
  have h2 : 1 ≤ 2 ^ (3 * L + 16) := Nat.one_le_two_pow
  have hN1 : N + 1 ≤ 2 ^ (3 * L + 17) := by omega
  have hr : 600 * j + 2 ≤ 2 ^ (L + 10) := by omega
  have hE : 6 * L + 47 ≤ (4 * L + 19) * (2 * 2 ^ L + 1) := by nlinarith
  have hF : (4 * L + 19) * (2 * 2 ^ L + 1) + 3 ≤ 48 * j * (2 ^ L + 1) := by
    generalize 2 ^ L = d at *
    have w546845 : 6 * d ≤ L * d := Nat.mul_le_mul_right d w911673
    have w826426 : (L + 2) * (d + 1) ≤ 4 * j * (d + 1) := Nat.mul_le_mul_right (d + 1) h4
    nlinarith
  have w740289 : (600 * j + 2) ^ 3 * (N + 1) ≤ 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1)) :=
    calc (600 * j + 2) ^ 3 * (N + 1) ≤ (2 ^ (L + 10)) ^ 3 * 2 ^ (3 * L + 17) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hr 3) hN1
      _ = 2 ^ (6 * L + 47) := by
        have h : (L + 10) * 3 + (3 * L + 17) = 6 * L + 47 := by ring
        rw [← pow_mul, ← pow_add, h]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hE
  have w203289 : 1 ≤ 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1)) := Nat.one_le_two_pow
  have w694113 : 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1) + 3) = 8 * 2 ^
      ((4 * L + 19) * (2 * 2 ^ L + 1)) := by ring
  calc _ ≤ 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1) + 3) := by omega
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hF

end w403962.w233010.w854193
