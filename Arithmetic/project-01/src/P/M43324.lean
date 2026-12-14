import P.M98170

namespace w439130.w611278

open w960567

private lemma w044360 (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

private lemma w288011 (n : ℕ) : 2 ^ ack 4 n ≤ ack 4 (n + 1) := by
  have hs : ack 4 (n + 1) = ack 3 (ack 4 n) := ack_succ_succ 3 n
  rw [hs, ack_three]
  have h1 : 1 ≤ 2 ^ ack 4 n := Nat.one_le_two_pow
  have h2 : 2 ^ (ack 4 n + 3) = 8 * 2 ^ ack 4 n := by rw [pow_add]; ring
  omega

private lemma w272874 (n : ℕ) : 2 ^ 2 ^ (n + 1) ≤ ack 4 (n + 2) := by
  have h1 : 2 ^ (n + 1) ≤ ack 4 (n + 1) :=
    (Nat.pow_le_pow_right (by norm_num) (lt_ack_right 4 n)).trans (w288011 n)
  exact (Nat.pow_le_pow_right (by norm_num) h1).trans (w288011 (n + 1))

private lemma w034193 (g : ℕ) :
    4 + (g * (g + 1) + 1) * g ≤ 2 ^ 2 ^ (g + 3) := by
  have hg : g + 1 ≤ 2 ^ g := w044360 g
  have h1 : 4 + (g * (g + 1) + 1) * g ≤ 4 * (g + 1) ^ 3 := by
    nlinarith [Nat.zero_le g, Nat.zero_le (g * g), Nat.zero_le (g * g * g)]
  have h2 : 2 ^ (g + 3) = 8 * 2 ^ g := by rw [pow_add]; ring
  have h3 : 3 * g + 2 ≤ 2 ^ (g + 3) := by omega
  calc 4 + (g * (g + 1) + 1) * g ≤ 4 * (g + 1) ^ 3 := h1
    _ ≤ 4 * (2 ^ g) ^ 3 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hg 3)
    _ = 2 ^ (3 * g + 2) := by ring
    _ ≤ 2 ^ 2 ^ (g + 3) := Nat.pow_le_pow_right (by norm_num) h3

private lemma w319080 (g : ℕ) :
    16 * (2 * (g + 1).factorial) ^ g ≤ 2 ^ (4 + (g * (g + 1) + 1) * g) := by
  have hf : (g + 1).factorial ≤ (2 ^ g) ^ (g + 1) :=
    (Nat.factorial_le_pow (g + 1)).trans (Nat.pow_le_pow_left (w044360 g) _)
  have h2 : 2 * (g + 1).factorial ≤ 2 ^ (g * (g + 1) + 1) :=
    calc 2 * (g + 1).factorial ≤ 2 * (2 ^ g) ^ (g + 1) := Nat.mul_le_mul_left 2 hf
      _ = 2 ^ (g * (g + 1) + 1) := by rw [← pow_mul]; ring
  calc 16 * (2 * (g + 1).factorial) ^ g ≤ 16 * (2 ^ (g * (g + 1) + 1)) ^ g :=
        Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left h2 g)
    _ = 2 ^ (4 + (g * (g + 1) + 1) * g) := by rw [← pow_mul]; ring

private lemma w714621 (g M : ℕ) :
    16 * (2 * (g + 1).factorial) ^ g ≤ ack 4 (g + M + 5) := by
  have h1 : 4 + (g * (g + 1) + 1) * g ≤ ack 4 (g + 4) :=
    (w034193 g).trans (w272874 (g + 2))
  calc 16 * (2 * (g + 1).factorial) ^ g ≤ 2 ^ (4 + (g * (g + 1) + 1) * g) :=
        w319080 g
    _ ≤ 2 ^ ack 4 (g + 4) := Nat.pow_le_pow_right (by norm_num) h1
    _ ≤ ack 4 (g + 4 + 1) := w288011 (g + 4)
    _ ≤ ack 4 (g + M + 5) := ack_mono_right 4 (by omega)

theorem w118905 : w927255 := by
  unfold w927255
  intro g M
  unfold w945811
  have hF : (0 : ℝ) < 2 * ((g + 1).factorial : ℝ) := by positivity
  have key : (16 : ℝ) * (2 * ((g + 1).factorial : ℝ)) ^ g ≤ (ack 4 (g + M + 5) : ℝ) := by
    exact_mod_cast w714621 g M
  calc (1 : ℝ) = 1 / 16 * (1 / (2 * ((g + 1).factorial : ℝ))) ^ g *
        (16 * (2 * ((g + 1).factorial : ℝ)) ^ g) := by
        rw [one_div_pow]; field_simp
    _ ≤ 1 / 16 * (1 / (2 * ((g + 1).factorial : ℝ))) ^ g * (ack 4 (g + M + 5) : ℝ) := by
        gcongr

end w439130.w611278

