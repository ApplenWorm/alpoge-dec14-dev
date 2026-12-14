module

public import P.M56327
import P.M43830

@[expose] public section

namespace w387988

private lemma w893363 (k : ℕ) : Real.exp k ≤ 3 ^ k := by
  rw [← mul_one (k : ℝ), Real.exp_nat_mul]
  have := Real.exp_one_lt_d9
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by norm_num at this ⊢; linarith) k

private lemma w823883 (A n : ℕ) : 0 < w997091 A n ∧
    w997091 A n ≤ 1 / 2 ∧
    6 * ((A : ℝ) + 1) * ((n : ℝ) + 1) * w997091 A n = 1 := by
  have w671926 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpos : 0 < 6 * ((A : ℝ) + 1) * ((n : ℝ) + 1) := by positivity
  refine ⟨by rw [w997091]; positivity, ?_, by rw [w997091]; field_simp⟩
  rw [w997091, div_le_div_iff₀ hpos (by norm_num)]
  nlinarith [mul_nonneg w671926 w143865]

private lemma w797925 (A n : ℕ) :
    (1 - w997091 A n / (4 - w997091 A n)) /
      (1 - (1 - w997091 A n / (4 - w997091 A n))) ≤
      24 * ((A : ℝ) + 1) * ((n : ℝ) + 1) := by
  obtain ⟨hη, w387727, w428883⟩ := w823883 A n
  generalize w997091 A n = η at hη w387727 w428883 ⊢
  have w710031 : 4 - η ≠ 0 := by linarith
  have w371724 : (1 - η / (4 - η)) / (1 - (1 - η / (4 - η))) * η = 4 - 2 * η := by
    rw [sub_sub_cancel]
    field_simp
    ring
  generalize (1 - η / (4 - η)) / (1 - (1 - η / (4 - η))) = k at w371724 ⊢
  nlinarith

private lemma w374025 (A n : ℕ) :
    (1 / ((n : ℝ) + 1) / 2 * w997091 A n /
      (16 * (Real.exp 25 * Real.exp 25) * ((A : ℝ) + 1)))⁻¹ ≤
      192 * 3 ^ 50 * ((A : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 := by
  have w671926 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have w962186 : Real.exp 25 ≤ 3 ^ 25 := by
    have := w893363 25
    rwa [Nat.cast_ofNat] at this
  have w502008 : Real.exp 25 * Real.exp 25 ≤ 3 ^ 50 := by
    calc Real.exp 25 * Real.exp 25 ≤ (3 : ℝ) ^ 25 * 3 ^ 25 :=
          mul_le_mul w962186 w962186 (Real.exp_pos _).le (by positivity)
      _ = 3 ^ 50 := by norm_num
  have heq : (1 / ((n : ℝ) + 1) / 2 * w997091 A n /
      (16 * (Real.exp 25 * Real.exp 25) * ((A : ℝ) + 1)))⁻¹ =
      192 * (Real.exp 25 * Real.exp 25) * ((A : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 := by
    rw [w997091]
    field_simp
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left w502008 (by norm_num)) (by positivity)) (by positivity)

private lemma w432147 (A n : ℕ) :
    Real.exp (3 * ((A : ℝ) + 1 + 1 + ((A : ℝ) + 1) ^ 2) + 6 + 3 ^ 25 *
      (192 * 3 ^ 50 * ((A : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2) ^
        (24 * ((A : ℝ) + 1) * ((n : ℝ) + 1))) ≤ w040656 A n := by
  have hK : 24 * ((A : ℝ) + 1) * ((n : ℝ) + 1) = ((24 * (A + 1) * (n + 1) : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hK, Real.rpow_natCast, w040656, Nat.cast_pow, Nat.cast_ofNat]
  convert w893363 (3 * ((A + 1) + 1 + (A + 1) ^ 2) + 6 +
      3 ^ 25 * (192 * 3 ^ 50 * (A + 1) ^ 2 * (n + 1) ^ 2) ^ (24 * (A + 1) * (n + 1))) using 2
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

theorem w620120 : w193084 := by
  intro A n G m hm hG hz h4 hA s hs
  have w671926 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hn : 1 ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  obtain ⟨hη, w387727, w428883⟩ := w823883 A n
  have w172928 : 6 * ((A : ℝ) + 1) * w997091 A n ≤ 1 / ((n : ℝ) + 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have w146387 : (1 : ℝ) ≤ 192 * 3 ^ 50 * ((A : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (by linarith))) (one_le_pow₀ hn)
  have hbound := w336974 (by linarith) hm hη w387727 (by positivity)
    (by rw [div_le_one (by linarith)]; exact hn) w172928 w146387 (w374025 A n)
    (w797925 A n) hG hz h4 (fun s h0 h12 => (hA s h0 h12).trans
      (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg s.im]))) hs
  rw [show 1 / ((n : ℝ) + 1) * m = m / ((n : ℝ) + 1) by ring] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right (w432147 A n) (Real.exp_pos _).le)

end w387988
