module
public import P.M17887

@[expose] public section

namespace w387988

open w351061 Real

private def w159316 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private lemma w430067 : w336002 = w159316 160 := rfl

private lemma w967756 : w854032 = w159316 2170 := rfl

private lemma w755935 {k : ℕ} (hk : 4 ≤ k) : 2 ^ 16 ≤ w159316 k := by
  unfold w159316
  have h : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  calc (2 : ℕ) ^ 16 = 2 ^ 2 ^ 4 := by norm_num
    _ ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h

private lemma w266384 {p : ℕ} (hp : 2 ^ 16 ≤ p) : (80 : ℝ) ≤ log p ^ 2 := by
  have hp' : ((2 : ℝ) ^ 16) ≤ (p : ℝ) := by exact_mod_cast hp
  have w463900 : 16 * log 2 ≤ log p := by
    calc 16 * log 2 = log ((2 : ℝ) ^ 16) := by rw [Real.log_pow]; norm_num
      _ ≤ log p := Real.log_le_log (by positivity) hp'
  have h2 := Real.log_two_gt_d9
  have w206190 : (11 : ℝ) ≤ log p := by linarith
  nlinarith

private lemma w838453 (hN : w593100.w202159) {F : Type} [Field F]
    [NumberField F] (W : WeierstrassCurve F) {p : ℕ} (hΔ : W.Δ ≠ 0) (hp : p.Prime)
    (w306891 : 2 ^ 16 ≤ p) (w619423 : ¬ w763110 W p) :
    w280357 (w420111 W) ≤ 2 / (p + 1) * ht (w420111 W) + log p ^ 2 := by
  have h3 : 3 ≤ p := le_trans (by norm_num) w306891
  have h := hN F W p hΔ hp h3 w619423
  have h80 := w266384 w306891
  simp only [w593100.w452801, Nat.cast_ofNat] at h
  linarith

theorem w125094 : w359623 := by
  intro hN F _ _ W p hΔ hp w125360 _ w619423
  have w306891 : 2 ^ 16 ≤ p := by
    rw [w430067] at w125360
    exact le_trans (w755935 (by norm_num)) w125360
  exact w838453 hN W hΔ hp w306891 w619423

theorem w131924 : w578296 := by
  intro hN F _ _ W p hΔ hp w125360 _ w619423
  have w306891 : 2 ^ 16 ≤ p := by
    rw [w967756] at w125360
    exact le_trans (w755935 (by norm_num)) w125360
  exact w838453 hN W hΔ hp w306891 w619423

end w387988
