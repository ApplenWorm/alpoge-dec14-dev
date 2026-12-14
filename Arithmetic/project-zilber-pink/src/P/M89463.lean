import P.M85888

noncomputable section
namespace w439130.F

lemma w391442 (X : ℂ) (hX : 2 ≤ ‖X‖) : ‖w249760 X‖ * ‖X‖ ≤ 16 := by
  have h1 : ‖X‖ ≤ ‖1 + X‖ + 1 := by
    have := norm_sub_le (1 + X) 1
    simpa using this
  have hpos : 0 < ‖1 + X‖ := by linarith
  have hsq : ‖X‖ ^ 2 ≤ 4 * ‖1 + X‖ ^ 2 := by nlinarith
  have hn : ‖w249760 X‖ = 4 * ‖X‖ / ‖1 + X‖ ^ 2 := by
    unfold w249760
    rw [norm_div, norm_mul, norm_pow]
    norm_num
  rw [hn, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

lemma w073630 (Y : ℂ) (hY : ‖Y‖ ≤ 1 / 2) : ‖w249760 Y‖ ≤ 16 * ‖Y‖ := by
  have h1 : 1 ≤ ‖1 + Y‖ + ‖Y‖ := by
    have := norm_sub_le (1 + Y) Y
    simpa using this
  have hpos : 0 < ‖1 + Y‖ := by linarith
  have hsq : 1 ≤ 4 * ‖1 + Y‖ ^ 2 := by nlinarith
  have hn : ‖w249760 Y‖ = 4 * ‖Y‖ / ‖1 + Y‖ ^ 2 := by
    unfold w249760
    rw [norm_div, norm_mul, norm_pow]
    norm_num
  rw [hn, div_le_iff₀ (by positivity)]
  have w597482 : 0 ≤ ‖Y‖ := norm_nonneg Y
  nlinarith

lemma w529768 (d : ℕ) (X : ℂ) (hX : (2 : ℝ) * 16 ^ d < ‖X‖) :
    ∀ m : ℕ, m + 1 ≤ d → ‖w249760^[m + 1] X‖ * ‖X‖ ≤ 16 ^ (m + 1) := by
  have w306891 : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  intro m
  induction m with
  | zero =>
    intro _
    simpa using w391442 X (by linarith)
  | succ m ih =>
    intro hm
    have w405475 := ih (by omega)
    set Y := w249760^[m + 1] X with w850221
    have w462571 : (16 : ℝ) ^ (m + 1) * 16 ≤ 16 ^ d := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have w437185 : 0 < ‖X‖ := by linarith
    have w597482 : 0 ≤ ‖Y‖ := norm_nonneg Y
    have w502759 : ‖Y‖ ≤ 1 / 2 := by
      by_contra hc
      rw [not_le] at hc
      nlinarith
    have w424931 : w249760^[m + 1 + 1] X = w249760 Y := by
      rw [Function.iterate_succ_apply']
    rw [w424931]
    have := w073630 Y w502759
    calc ‖w249760 Y‖ * ‖X‖ ≤ 16 * ‖Y‖ * ‖X‖ := by gcongr
      _ = 16 * (‖Y‖ * ‖X‖) := by ring
      _ ≤ 16 * 16 ^ (m + 1) := by gcongr
      _ = 16 ^ (m + 1 + 1) := by ring

theorem w776322 : w332918 := by
  intro d z i j hij w080892 w619423
  obtain ⟨m, rfl⟩ : ∃ m, j = i + (m + 1) := ⟨j - i - 1, by omega⟩
  have hm : m + 1 ≤ d := by omega
  rw [add_comm i (m + 1), Function.iterate_add_apply]
  set X := w249760^[i] z with w836095
  have hb := w529768 d X w619423 m hm
  have w306891 : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  have w462571 : (16 : ℝ) ^ (m + 1) ≤ 16 ^ d := pow_le_pow_right₀ (by norm_num) hm
  have w437185 : 0 < ‖X‖ := by linarith
  have w597482 : 0 ≤ ‖w249760^[m + 1] X‖ := norm_nonneg _
  by_contra hc
  rw [not_le] at hc
  nlinarith

end w439130.F
