module
public import P.M28522
public import P.M31919

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606

private theorem w140261 {B₁ B₂ X k : ℝ} (h₁ : 0 ≤ B₁) (h₂ : 0 ≤ B₂) (hX : 1 ≤ X)
    (hk : (2 * B₁ + B₂ ^ 2 + 1) * X ≤ k) : B₁ * X + B₂ * Real.log (k + 1) < k := by
  by_contra h
  push_neg at h
  have w532320 : 0 ≤ k := le_trans (mul_nonneg (by positivity) (by linarith)) hk
  have hab := w480583 k (B₁ * X) B₂ w532320 h₂ h
  have h3 := mul_le_mul_of_nonneg_left hX (sq_nonneg B₂)
  linarith

theorem w333685 : w755536 := by
  intro a s c n e d t m k X E Y ha hy N hA hak hd hm1 hmn hX hE hY w676859 w827297 hhy w053627 hN
  have hA' : (w357055 s c n e d t : ℝ) ≤ a := by exact_mod_cast hA
  simp only [w357055] at hA'
  push_cast at hA'
  have hc : (0 : ℝ) < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · norm_num [h] at w827297
    · exact_mod_cast h
  have w820797 : 0 < ha := by
    by_contra h
    push_neg at h
    have := mul_le_mul_of_nonneg_left h hc.le
    rw [mul_zero] at this
    linarith
  have w966046 : (0 : ℝ) ≤ X := by linarith
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hMN : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hQ : (1 : ℝ) ≤ n := le_trans hM hMN
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have w913887 : (0 : ℝ) ≤ (a : ℝ) * X := mul_nonneg (Nat.cast_nonneg a) w966046
  have w532320 : 0 ≤ k := le_trans w913887 hak
  have hL : 0 ≤ Real.log (k + 1) := Real.log_nonneg (by linarith)
  have w853793 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hQ
  have w314838 : (2 * (6 * (c : ℝ) * (t + 1) * d * (n : ℝ) ^ 3 * (1 + e)) +
      (6 * (c : ℝ) * (t + 1) * d * (n : ℝ) ^ 3 * e) ^ 2 + 1) * X ≤ k := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ w966046) hak
    have h1 : (0 : ℝ) ≤ (c : ℝ) * s + 2 * c * (1 + e) := by positivity
    linarith [sq_nonneg (2 * (c : ℝ) * e)]
  have w854543 : (2 * ((c : ℝ) * s + 2 * c * (1 + e)) + (2 * (c : ℝ) * e) ^ 2 + 1) * X ≤ k := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ w966046) hak
    have h1 : (0 : ℝ) ≤ 6 * (c : ℝ) * (t + 1) * d * (n : ℝ) ^ 3 * (1 + e) := by positivity
    linarith [sq_nonneg (6 * (c : ℝ) * (t + 1) * d * (n : ℝ) ^ 3 * e)]
  have w898998 := w140261 (by positivity) (by positivity) hX w314838
  have w027925 := w140261 (by positivity) (by positivity) hX w854543
  refine ⟨fun h2 => ?_, ?_⟩
  ·
    have hk := w053627 h2
    have w148147 : 2 * (c : ℝ) * E ≤ 2 * c * ((1 + e) * X + e * Real.log (k + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have : (c : ℝ) * (s * X) < c * hy := by linarith
    exact lt_of_mul_lt_mul_left this hc.le
  ·
    have w019127 : 0 ≤ E + Y := by linarith
    have hG : (0 : ℝ) < c * (t + 1) := by positivity
    have w759933 : 6 * ((c : ℝ) * (t + 1)) * (d * (n : ℝ) ^ 3 * (E + Y)) ≤ k := by
      have := mul_le_mul_of_nonneg_left w676859
        (by positivity : (0 : ℝ) ≤ 6 * (c : ℝ) * (t + 1) * d * (n : ℝ) ^ 3)
      linarith
    have w190203 : 0 ≤ k * ha := mul_nonneg w532320 w820797.le
    have hden : (((4 * d * (t + 1) : ℕ) : ℝ) + 1) = 4 * (d : ℝ) * (t + 1) + 1 := by push_cast; ring
    rw [hden]
    have w567160 : (0 : ℝ) < 4 * (d : ℝ) * (t + 1) + 1 := by positivity
    have hp₁ : (d : ℝ) * hy / (4 * (d : ℝ) * (t + 1) + 1) ≤ k * ha / (4 * (t + 1)) + m * E := by
      rw [div_le_iff₀ w567160]
      have h1 : (d : ℝ) * hy ≤ d * (k * ha + m * E) := mul_le_mul_of_nonneg_left hhy (by linarith)
      have h2 : (m : ℝ) * E * d ≤ m * E * (4 * (d : ℝ) * (t + 1) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [mul_nonneg (by linarith : (0:ℝ) ≤ d) ht]) (by positivity)
      have h3 : k * ha / (4 * (t + 1)) * (4 * (d : ℝ) * (t + 1) + 1) =
          d * (k * ha) + k * ha / (4 * (t + 1)) := by
        field_simp
      have h4 : 0 ≤ k * ha / (4 * (t + 1)) := by positivity
      linarith
    have hch : ((m.choose 2 : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 / 2 := by
      rw [Nat.cast_choose_two ℝ m]
      have hm0 : (0 : ℝ) ≤ m := by linarith
      linarith [show (m : ℝ) * ((m : ℝ) - 1) = (m : ℝ) ^ 2 - m by ring]
    have w983528 : (0 : ℝ) ≤ ((m.choose 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hp₂ : ((m.choose 2 : ℕ) : ℝ) * N ≤ 2 * d * (m : ℝ) ^ 3 * (E + Y) := by
      have h1 := mul_le_mul_of_nonneg_left hN w983528
      have h2 := mul_le_mul_of_nonneg_right hch
        (by positivity : (0 : ℝ) ≤ 4 * d * m * (E + Y))
      linarith
    have hM3 : (m : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hMN 3
    have hp₃ : (d : ℝ) * E + m * E + 2 * d * (m : ℝ) ^ 3 * (E + Y) ≤ 4 * (d * (n : ℝ) ^ 3 * (E + Y)) := by
      have w073284 : (E + Y) * 1 ≤ (E + Y) * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_left w853793 w019127
      have h1 : (d : ℝ) * E ≤ d * (E + Y) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have w860464 : (d : ℝ) * ((E + Y) * 1) ≤ d * ((E + Y) * (n : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left w073284 (by linarith)
      have w038899 : (n : ℝ) ≤ (n : ℝ) ^ 3 := le_self_pow₀ hQ (by norm_num)
      have w682920 : (m : ℝ) ≤ d * (n : ℝ) ^ 3 := by
        have := mul_le_mul_of_nonneg_right hD (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3)
        linarith
      have h2 : (m : ℝ) * E ≤ d * (n : ℝ) ^ 3 * (E + Y) :=
        mul_le_mul w682920 (by linarith) hE (by positivity)
      have h3 := mul_le_mul_of_nonneg_left hM3 (by positivity : (0 : ℝ) ≤ 2 * d * (E + Y))
      linarith
    have hp₄ : 4 * ((d : ℝ) * (n : ℝ) ^ 3 * (E + Y)) ≤ 2 / 3 * (k / (c * (t + 1))) := by
      rw [mul_div_assoc', le_div_iff₀ hG]
      linarith
    have w515796 : k / (c * (t + 1)) ≤ k * ha / (t + 1) := by
      rw [div_le_div_iff₀ hG (by positivity)]
      have := mul_le_mul_of_nonneg_left w827297 (by positivity : (0 : ℝ) ≤ k * (t + 1))
      linarith
    have hp₆ : k * ha / (4 * ((t : ℝ) + 1)) = 1 / 4 * (k * ha / (t + 1)) := by
      rw [one_div_mul_eq_div, div_div, mul_comm ((t : ℝ) + 1) 4]
    have w916544 : 1 / ((t : ℝ) + 1) * k * ha = k * ha / (t + 1) := by
      rw [one_div_mul_eq_div, div_mul_eq_mul_div]
    have w625094 : 0 ≤ k * ha / (t + 1) := by positivity
    rw [w916544]
    linarith

end w439130.v447140.v804606
