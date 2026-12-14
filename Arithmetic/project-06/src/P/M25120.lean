module
public import P.M92373

@[expose] public section

namespace w439130.V.v817492

private theorem w302957 (x : ℕ) : w351061.w719260 3 x = 2 ^ 2 ^ 2 ^ x := rfl

private theorem w949806 {s t : ℕ} (h : s ≤ t) : 2 ^ 2 ^ s ≤ 2 ^ 2 ^ t :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem w362889 {l t b : ℕ} (hl : 3 ≤ l) (ha : 2 ^ (l + 1) + 2 ≤ 2 ^ 2 ^ t)
    (hb : b ≤ 2 ^ 2 ^ t) : w522146 (2 ^ (l + 1)) b ≤ 2 ^ 2 ^ (t + (2 * l + 5)) := by
  have w306891 : 2 ^ 4 ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have w754179 : 2 ^ (l + 1) + 10 ≤ 2 ^ (l + 2) := by rw [pow_succ 2 (l + 1)]; omega
  have hsum : 2 ^ (l + 1) + b + 2 ≤ 2 ^ (2 ^ t + 1) := by rw [pow_succ]; omega
  have w354342 : (2 ^ (l + 1) + 10) ^ 2 ≤ 2 ^ (2 * l + 4) :=
    calc (2 ^ (l + 1) + 10) ^ 2 ≤ (2 ^ (l + 2)) ^ 2 := Nat.pow_le_pow_left w754179 2
      _ = 2 ^ (2 * l + 4) := by rw [← pow_mul]; ring_nf
  have ht : 2 ^ t + 1 ≤ 2 ^ (t + 1) := by
    have := Nat.one_le_two_pow (n := t)
    rw [pow_succ]; omega
  unfold w522146
  calc (2 ^ (l + 1) + b + 2) ^ (2 ^ (l + 1) + 10) ^ 2
      ≤ (2 ^ (2 ^ t + 1)) ^ (2 ^ (l + 1) + 10) ^ 2 := Nat.pow_le_pow_left hsum _
    _ ≤ (2 ^ (2 ^ t + 1)) ^ 2 ^ (2 * l + 4) := Nat.pow_le_pow_right (by positivity) w354342
    _ = 2 ^ ((2 ^ t + 1) * 2 ^ (2 * l + 4)) := by rw [← pow_mul]
    _ ≤ 2 ^ (2 ^ (t + 1) * 2 ^ (2 * l + 4)) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ ht)
    _ = 2 ^ 2 ^ (t + (2 * l + 5)) := by rw [← pow_add]; congr 2; omega

private theorem w461879 {l : ℕ} (hl : 3 ≤ l) : ∀ n t b : ℕ, 2 ^ (l + 1) + 2 ≤ 2 ^ 2 ^ t →
    b ≤ 2 ^ 2 ^ t → (w522146 (2 ^ (l + 1)))^[n] b ≤ 2 ^ 2 ^ (t + n * (2 * l + 5))
  | 0, t, b, _, hb => by simpa using hb
  | n + 1, t, b, ha, hb => by
    rw [Function.iterate_succ_apply]
    calc _ ≤ 2 ^ 2 ^ (t + (2 * l + 5) + n * (2 * l + 5)) :=
          w461879 hl n _ _ (ha.trans (w949806 (by omega))) (w362889 hl ha hb)
      _ = _ := by congr 2; ring

private theorem w988879 (g : ℕ) :
    20000 * (g + 1) ^ 4 + g + 3 + 9 ^ 9 * (3 * (g + 1) + 3) * (2 * (20000 * (g + 1) ^ 4) + 5) + (2 * g + 5)
      ≤ 10 ^ 15 * (g + 1) ^ 5 := by
  have hq : (g + 1) ^ 4 ≤ (g + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hu : g + 1 ≤ (g + 1) ^ 5 := by
    calc g + 1 = (g + 1) ^ 1 := (pow_one _).symm
      _ ≤ (g + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have w313712 : 1 ≤ (g + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have w728137 : (3 * (g + 1) + 3) * (2 * (20000 * (g + 1) ^ 4) + 5) ≤ 6 * 40005 * (g + 1) ^ 5 := by
    calc (3 * (g + 1) + 3) * (2 * (20000 * (g + 1) ^ 4) + 5) ≤ (6 * (g + 1)) * (40005 * (g + 1) ^ 4) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 6 * 40005 * (g + 1) ^ 5 := by ring
  have w619423 : 9 ^ 9 * (3 * (g + 1) + 3) * (2 * (20000 * (g + 1) ^ 4) + 5) ≤
      9 ^ 9 * (6 * 40005 * (g + 1) ^ 5) := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ w728137
  linarith

theorem w447110 : w958737 := by
  intro g
  dsimp only
  have hE := w988879 g
  have hl : 3 ≤ 20000 * (g + 1) ^ 4 := by
    have := Nat.one_le_pow 4 (g + 1) (by omega); omega
  generalize 20000 * (g + 1) ^ 4 = l at hl hE ⊢
  have ha : 2 ^ (l + 1) + 2 ≤ 2 ^ 2 ^ (l + g + 3) := by
    have h2 : 2 ≤ 2 ^ (l + 1) := Nat.le_self_pow (by omega) 2
    have hlt : l + 2 ≤ 2 ^ (l + g + 3) :=
      (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    calc 2 ^ (l + 1) + 2 ≤ 2 ^ (l + 2) := by rw [pow_succ 2 (l + 1)]; omega
      _ ≤ 2 ^ 2 ^ (l + g + 3) := Nat.pow_le_pow_right (by norm_num) hlt
  have hb : 2 * 2 ^ 2 ^ g ≤ 2 ^ 2 ^ (l + g + 3) := by
    have hg : 2 ^ g + 1 ≤ 2 ^ (g + 1) := by
      have := Nat.one_le_two_pow (n := g)
      rw [pow_succ]; omega
    calc 2 * 2 ^ 2 ^ g = 2 ^ (2 ^ g + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ 2 ^ (g + 1) := Nat.pow_le_pow_right (by norm_num) hg
      _ ≤ 2 ^ 2 ^ (l + g + 3) := w949806        (by omega)
  have w512847 := w461879 hl (9 ^ 9 * (3 * (g + 1) + 3)) _ _ ha hb
  rw [Function.iterate_mul] at w512847
  generalize ((w522146 (2 ^ (l + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g) = Z at w512847 ⊢
  generalize l + g + 3 + 9 ^ 9 * (3 * (g + 1) + 3) * (2 * l + 5) = T at w512847 hE
  have w462571 : Z ^ (2 * g + 5) ≤ 2 ^ 2 ^ (T + (2 * g + 5)) :=
    calc Z ^ (2 * g + 5) ≤ (2 ^ 2 ^ T) ^ (2 * g + 5) := Nat.pow_le_pow_left w512847 _
      _ = 2 ^ (2 ^ T * (2 * g + 5)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (2 ^ T * 2 ^ (2 * g + 5)) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)
      _ = 2 ^ 2 ^ (T + (2 * g + 5)) := by rw [← pow_add]
  rw [w302957]
  calc 2 ^ Z ^ (2 * g + 5) ≤ 2 ^ 2 ^ 2 ^ (T + (2 * g + 5)) := Nat.pow_le_pow_right (by norm_num) w462571
    _ ≤ 2 ^ 2 ^ 2 ^ (10 ^ 15 * (g + 1) ^ 5) :=
        w949806 (Nat.pow_le_pow_right (by norm_num) hE)

end w439130.V.v817492
