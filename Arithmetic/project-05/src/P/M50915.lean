import P.M57609

namespace w439130.w873140

private theorem w222364 (b n : ℕ) (a e σ : ℝ) (hb' : (1 : ℝ) ≤ b) (hn' : (1 : ℝ) ≤ n)
    (he0 : 0 < e) (he : e ≤ 1 / 4) (ha : 3 ≤ a) (hσ : 320 * (b : ℝ) ^ 3 * n * a / e ^ 2 ≤ σ) :
    80 * b ≤ e / (2 * b) * (e / (2 * b) / (n * a) * σ) ∧
    8 * (e / (2 * b) * (e / (2 * b) / (n * a) * σ)) ≤ e / (2 * b) / (n * a) * σ ∧
    2 * b * (e / (2 * b) * (e / (2 * b) / (n * a) * σ)) = e * (e / (2 * b) / (n * a) * σ) ∧
    24 * (e / (2 * b) / (n * a) * σ) ≤ σ ∧ 3 * σ ≤ n * a * σ ∧
    8 * b * (n * a * σ * (e / (2 * b) / (n * a) * σ)) ≤ σ ^ 2 ∧ 1000 * b * n ≤ σ ∧
    b * (σ ^ 2 + e / (2 * b) * (e / (2 * b) / (n * a) * σ) + 2) < σ ^ 3 := by
  set N := e / (2 * b) / (n * a) * σ with w902749
  set Δ := e / (2 * b) * N with w730101
  have w055743 : (0 : ℝ) < b := by linarith
  have ha0 : 0 < a := by linarith
  have hna : (3 : ℝ) ≤ n * a := by nlinarith
  have hK : 320 * (b : ℝ) ^ 3 * n * a ≤ e ^ 2 * σ := by
    rwa [div_le_iff₀ (by positivity), mul_comm σ] at hσ
  have w732630 : 0 < σ := by
    have : 0 < e ^ 2 * σ := lt_of_lt_of_le (by positivity) hK
    exact pos_of_mul_pos_right this (by positivity)
  have hN : N = e * σ / (2 * b * (n * a)) := by rw [w902749]; field_simp
  have hΔ : Δ = e ^ 2 * σ / (4 * b ^ 2 * (n * a)) := by rw [w730101, w902749]; field_simp; ring
  have w595136 : 0 ≤ N := by positivity
  have hu : e / (2 * b) ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have w654005 : 24 * N ≤ σ := by
    rw [hN, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hb' w732630.le]
  have w924906 : (b : ℝ) ≤ b ^ 3 := by nlinarith
  have w985405 : 15360 * (b : ℝ) * n ≤ σ := by
    have w441559 : e ^ 2 ≤ 1 / 16 := by nlinarith
    have : 16 * (320 * (b : ℝ) ^ 3 * n * a) ≤ σ := by
      nlinarith [mul_le_mul_of_nonneg_right w441559 w732630.le]
    nlinarith [mul_le_mul_of_nonneg_right w924906 (by positivity : (0 : ℝ) ≤ n)]
  have w504895 : 8 * Δ ≤ N := by rw [w730101]; nlinarith
  refine ⟨?_, w504895, ?_, w654005, by nlinarith, ?_, by nlinarith, ?_⟩
  · rw [hΔ, le_div_iff₀ (by positivity)]; nlinarith
  · rw [w730101]; field_simp
  · rw [hN]
    have : n * a * σ * (e * σ / (2 * b * (n * a))) = e * σ ^ 2 / (2 * b) := by field_simp
    rw [this, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ b * σ ^ 2)]
  · have hσ1 : 15360 * (b : ℝ) ≤ σ := by nlinarith
    have w733272 : Δ ≤ σ := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hσ1 (sq_nonneg σ), mul_le_mul_of_nonneg_left hσ1 w732630.le]

theorem w843778 : w344962 := by
  intro b n a e σ P hS hP
  subst hP
  obtain ⟨hb, hn, ⟨he0, he⟩, ⟨ha, -⟩, hσ⟩ := hS
  exact w222364 b n a e σ (by exact_mod_cast hb) (by exact_mod_cast hn) he0 he ha hσ

end w439130.w873140
