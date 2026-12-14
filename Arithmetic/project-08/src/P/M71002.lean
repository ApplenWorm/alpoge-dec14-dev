module

public import P.M45620

@[expose] public section

namespace w387988.w593100

open w351061 NumberField Real Module WeierstrassCurve

variable {F : Type} [Field F] [NumberField F]

private lemma w552000 (x : F) : 0 ≤ ht x := by
  unfold ht
  positivity

private lemma w466381 : 1 ≤ 1 + log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h]

private lemma w630304 : log 1728 ≤ 8 := by
  have h : log 1728 ≤ log (2 ^ 11) := log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h
  push_cast at h
  linarith [Real.log_two_lt_d9]

theorem w439928 : w210405 := by
  intro hR hT A hA F _ _ W p hΔ hp w692786 w619423
  have w712974 := hA (finrank ℚ F) F rfl W hΔ
  have w489504 := hR F W p hΔ hp (by omega) w619423
  obtain ⟨hsplit, ha⟩ := hT F W hΔ
  have hl := w466381 (F := F)
  set l := 1 + log |(discr F : ℝ)|
  set x := ht (w420111 W)
  have hp' : (14 : ℝ) ≤ p + 1 := by exact_mod_cast Nat.succ_le_succ w692786
  have w762077 : 2 / ((p : ℝ) + 1) ≤ 1 / 7 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have w973865 := mul_le_mul_of_nonneg_right w762077 (w552000 (w420111 W))
  have hmax := mul_le_mul_of_nonneg_left (le_max_right (w072606 W) (x - log 1728))
    (by norm_num : (0 : ℝ) ≤ (1 - 5 * (1 / 3600)) / 6)
  have w138681 : 0 ≤ (A (finrank ℚ F) 3599 : ℝ) * l := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  simp only [w452801, w809979, Nat.cast_ofNat] at w489504 ⊢
  push_cast
  linarith [w630304]

end w387988.w593100
