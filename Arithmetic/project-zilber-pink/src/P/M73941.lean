module

public import P.M24606

public section

namespace w439130.v262029.w988133.v477383
open w439130.V.v817492 w439130.One

namespace w964574

theorem w671133 {B m n : ℕ} (hB : 1 ≤ B) (h : m ≤ n) : B ^ m ≤ B ^ n :=
  Nat.pow_le_pow_right hB h

theorem w296021 {B c : ℕ} (k : ℕ) (hB : 2 ≤ B) (hc : c ≤ 2 ^ k) : c ≤ B ^ k :=
  hc.trans (Nat.pow_le_pow_left hB k)

theorem v315885 {B k : ℕ} (hB : 1 ≤ B) (hk : 1 ≤ k) : B ≤ B ^ k := by
  simpa using w671133 hB hk

theorem w778085 {a B : ℕ} (h : a + 2 ≤ B) : a ^ 3 + 12 * a + 8 ≤ B ^ 3 := by
  have h3 : (a + 2) ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left h 3
  have w694113 : (a + 2) ^ 3 = a ^ 3 + 6 * a ^ 2 + 12 * a + 8 := by ring
  omega

theorem w088283 {a B : ℕ} (h : a + 2 ≤ B) : 2 * a ^ 3 + 2 * a + 2 ≤ B ^ 4 := by
  have h3 := w778085 h
  have e : B ^ 4 = B * B ^ 3 := by ring
  have h2 : 2 * B ^ 3 ≤ B * B ^ 3 := Nat.mul_le_mul_right _ (by omega)
  omega

theorem w733863 {a B N s' W : ℕ} (hB : a + 2 ≤ B) (hN : N ≤ a) (hs : s' ≤ a) (hW : W ≤ a ^ 3) :
    w410924 N s' W ≤ B ^ (6 * a + 4) := by
  unfold w410924
  have hB1 : 1 ≤ B := by omega
  have w625837 : 2 * W + 1 ≤ B ^ 4 := by have := w088283 hB; omega
  have h1 : (2 * W + 1) ^ N ≤ B ^ (4 * a) :=
    calc (2 * W + 1) ^ N ≤ (B ^ 4) ^ N := Nat.pow_le_pow_left w625837 N
      _ = B ^ (4 * N) := by rw [← pow_mul]
      _ ≤ B ^ (4 * a) := w671133 hB1 (by omega)
  have h2 : (N + 1) ^ (N + s' + 1) ≤ B ^ (2 * a + 1) :=
    calc (N + 1) ^ (N + s' + 1) ≤ B ^ (N + s' + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ B ^ (2 * a + 1) := w671133 hB1 (by omega)
  have w911673 : 6 ≤ B ^ 3 := w296021 3 (by omega) (by norm_num)
  calc 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1) ≤ B ^ 3 * B ^ (4 * a) * B ^ (2 * a + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul w911673 h1) h2
    _ = B ^ (6 * a + 4) := by rw [← pow_add, ← pow_add]; ring_nf

theorem w850193 {a B N s' W : ℕ} (hB : a + 2 ≤ B) (hN : N ≤ a) (hs : s' ≤ a) (hW : W ≤ a ^ 3) :
    w888162 N s' W ≤ B ^ (6 * a + 10) := by
  unfold w888162
  have hc := w733863 hB hN hs hW
  have h1 : (N + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : w410924 N s' W + 1 ≤ 2 * B ^ (6 * a + 4) := by
    have := Nat.one_le_pow (6 * a + 4) B (by omega)
    omega
  have w306891 : 16 ≤ B ^ 4 := w296021 4 (by omega) (by norm_num)
  calc 8 * (N + 1) ^ 2 * (w410924 N s' W + 1) ≤ 8 * B ^ 2 * (2 * B ^ (6 * a + 4)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 8 h1) h2
    _ = 16 * (B ^ 2 * B ^ (6 * a + 4)) := by ring
    _ ≤ B ^ 4 * (B ^ 2 * B ^ (6 * a + 4)) := Nat.mul_le_mul_right _ w306891
    _ = B ^ (6 * a + 10) := by rw [← pow_add, ← pow_add]; ring_nf

theorem w448514 {a B N W D l' : ℕ} (hB : a + 2 ≤ B) (hN : N ≤ a) (hW : W ≤ a ^ 3) (hD : D ≤ W)
    (hl : l' ≤ D) : w988167 N W D l' ≤ B ^ 8 := by
  unfold w988167
  have h2 : W + N + 2 ≤ B ^ 3 := by have := w778085 hB; omega
  have h3 : D + l' + 2 ≤ B ^ 4 := by have := w088283 hB; omega
  calc (N + 2) * (W + N + 2) * (D + l' + 2) ≤ B * B ^ 3 * B ^ 4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) h2) h3
    _ = B ^ 8 := by ring

theorem w604333 {a g B N : ℕ} (hB : a + g + 2 ≤ B) (hN : N ≤ a) : w023100 N g ≤ B ^ 3 := by
  unfold w023100
  calc (N + 1) * (2 * g + N + 2) ≤ B * (2 * B) := Nat.mul_le_mul (by omega) (by omega)
    _ = 2 * B * B := by ring
    _ ≤ B * B * B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = B ^ 3 := by ring

theorem w016565 {a g B N W D l' : ℕ} (hB : a + g + 2 ≤ B) (hN : N ≤ a) (hW : W ≤ a ^ 3) (hD : D ≤ W)
    (hl : l' ≤ D) : w326601 N g W D l' ≤ B ^ 12 := by
  unfold w326601
  have hB1 : 1 ≤ B := by omega
  have hcs := w448514 (by omega : a + 2 ≤ B) hN hW hD hl
  have w082701 := w604333 hB hN
  have hNN : N * N ≤ B ^ 2 := by
    calc N * N ≤ B * B := Nat.mul_le_mul (by omega) (by omega)
      _ = B ^ 2 := by ring
  have w959454 : B ^ 3 ≤ B ^ 8 := w671133 hB1 (by norm_num)
  have w809874 : B ^ 2 ≤ B ^ 8 := w671133 hB1 (by norm_num)
  have w310665 : 4 ≤ B ^ 8 := w296021 8 (by omega) (by norm_num)
  have w306891 : 16 ≤ B ^ 4 := w296021 4 (by omega) (by norm_num)
  calc 4 * (w988167 N W D l' + w023100 N g + N * N + 4) ≤ 16 * B ^ 8 := by omega
    _ ≤ B ^ 4 * B ^ 8 := Nat.mul_le_mul_right _ w306891
    _ = B ^ 12 := by ring

theorem w833811 {a g B N W D l' : ℕ} (hB : a + g + 2 ≤ B) (hN : N ≤ a) (hW : W ≤ a ^ 3) (hD : D ≤ W)
    (hl : l' ≤ D) : w085921 N g W D l' ≤ B ^ 23 := by
  unfold w085921
  have hB1 : 1 ≤ B := by omega
  have hcs := w448514 (by omega : a + 2 ≤ B) hN hW hD hl
  have w082701 := w604333 hB hN
  have w959454 : B ^ 3 ≤ B ^ 8 := w671133 hB1 (by norm_num)
  have w310665 : 3 ≤ B ^ 8 := w296021 8 (by omega) (by norm_num)
  have h1 : w988167 N W D l' + w023100 N g + 3 ≤ 3 * B ^ 8 := by omega
  have h2 : (N + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h3 : w023100 N g + g + 2 ≤ 2 * B ^ 3 := by
    have := v315885 hB1 (by norm_num : 1 ≤ 3)
    omega
  have w678956 : 600 ≤ B ^ 10 := w296021 10 (by omega) (by norm_num)
  calc 100 * (w988167 N W D l' + w023100 N g + 3) * (N + 1) ^ 2 * (w023100 N g + g + 2)
      ≤ 100 * (3 * B ^ 8) * B ^ 2 * (2 * B ^ 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 100 h1) h2) h3
    _ = 600 * B ^ 13 := by ring
    _ ≤ B ^ 10 * B ^ 13 := Nat.mul_le_mul_right _ w678956
    _ = B ^ 23 := by ring

end w964574

open w964574 in
theorem w358618 : w964574 := by
  intro a g N s' W D l' hN hs hW hD hl
  unfold w412083 w522146
  obtain ⟨B, w332491⟩ : ∃ B, a + g + 2 = B := ⟨_, rfl⟩
  rw [w332491]
  have hB : a + g + 2 ≤ B := w332491.le
  have w239411 : a + 2 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have w347809 : 2 ≤ B := by omega
  have hvc := w850193 w239411 hN hs hW
  have hvs := w833811 hB hN hW hD hl
  have w604799 := w016565 hB hN hW hD hl
  have hcc := w733863 w239411 hN hs hW
  have hpos : ∀ k, 1 ≤ B ^ k := fun k => Nat.one_le_pow k B (by omega)
  have w376869 : 8 ≤ B ^ 3 := w296021 3 w347809 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h1 : B ^ (6 * a + 10) ≤ B ^ (6 * a + 49) := w671133 hB1 (by omega)
    have h2 : 2 * B ^ (6 * a + 49) ≤ B ^ (6 * a + 50) :=
      calc 2 * B ^ (6 * a + 49) ≤ B * B ^ (6 * a + 49) := Nat.mul_le_mul_right _ w347809
        _ = B ^ (6 * a + 50) := by rw [← pow_succ']
    have h3 : 2 * B ≤ B ^ (6 * a + 49) :=
      calc 2 * B ≤ B * B := Nat.mul_le_mul_right _ w347809
        _ = B ^ 2 := by ring
        _ ≤ B ^ (6 * a + 49) := w671133 hB1 (by omega)
    omega
  · exact hvs.trans (w671133 hB1 (by omega))
  ·
    have h1 : w326601 N g W D l' + 1 ≤ 2 * B ^ 12 := by have := hpos 12; omega
    have h2 : w888162 N s' W * w085921 N g W D l' + 1 ≤ 2 * (B ^ (6 * a + 10) * B ^ 23) := by
      have h := Nat.mul_le_mul hvc hvs
      have := Nat.mul_le_mul (hpos (6 * a + 10)) (hpos 23)
      omega
    calc 2 * (w326601 N g W D l' + 1) * (w888162 N s' W * w085921 N g W D l' + 1)
        ≤ 2 * (2 * B ^ 12) * (2 * (B ^ (6 * a + 10) * B ^ 23)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2
      _ = 8 * (B ^ 12 * (B ^ (6 * a + 10) * B ^ 23)) := by ring
      _ ≤ B ^ 3 * (B ^ 12 * (B ^ (6 * a + 10) * B ^ 23)) := Nat.mul_le_mul_right _ w376869
      _ = B ^ (6 * a + 48) := by rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
      _ ≤ B ^ (6 * a + 50) := w671133 hB1 (by omega)
  ·
    have h1 : (N + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : B ^ 2 ≤ B ^ (6 * a + 4) := w671133 hB1 (by omega)
    have := hpos 2
    calc w410924 N s' W + 3 * (N + 1) ^ 2 + 4 ≤ 8 * B ^ (6 * a + 4) := by omega
      _ ≤ B ^ 3 * B ^ (6 * a + 4) := Nat.mul_le_mul_right _ w376869
      _ = B ^ (6 * a + 7) := by rw [← pow_add]; ring_nf
      _ ≤ B ^ (6 * a + 50) := w671133 hB1 (by omega)
  ·
    have hc := w778085 w239411
    have ht := w088283 w239411
    have w785563 : W + 1 ≤ B ^ 3 := by omega
    have h1 : D + l' + N + 2 ≤ B ^ 4 := by omega
    have h4 : 4 ≤ B ^ 2 := w296021 2 w347809 (by norm_num)
    calc 4 * (W + 1) * (D + l' + N + 2) ≤ B ^ 2 * B ^ 3 * B ^ 4 :=
          Nat.mul_le_mul (Nat.mul_le_mul h4 w785563) h1
      _ = B ^ 9 := by ring
      _ ≤ B ^ (6 * a + 50) := w671133 hB1 (by omega)
  ·
    exact w671133 hB1 (by nlinarith)

end w439130.v262029.w988133.v477383
