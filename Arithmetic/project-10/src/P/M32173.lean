import P.M74246
import P.M66878

noncomputable section
namespace w439130.E.w816080

theorem w240978 {x J : ℝ} (hx : 0 ≤ x) (h : x ^ 10 ≤ J) : x ≤ J ^ (1 / 10 : ℝ) := by
  calc x = (x ^ 10) ^ ((10 : ℕ) : ℝ)⁻¹ := (Real.pow_rpow_inv_natCast hx (by norm_num)).symm
    _ ≤ J ^ ((10 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = J ^ (1 / 10 : ℝ) := by norm_num

theorem w515940 : w878738 := by
  intro _ A d n S b C J t Q h
  have hQ' : (100 : ℝ) ≤ Q := by exact_mod_cast h.w118401
  have w146387 : (1 : ℝ) ≤ Q := by linarith
  have hsq : (100 : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hQ' 2
  have h2 : (Q : ℝ) ^ 2 ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ w146387 (by norm_num)
  have w574991 : (4000 : ℝ) ≤ t := by linarith [h.w115822, hsq, h2]
  have w038255 : (1 : ℝ) ≤ t := by linarith
  have w846707 : (0 : ℝ) ≤ t := by linarith
  have hb : 20 ≤ b := h.w641148.w233750
  have w074740 : (1 : ℝ) ≤ t ^ b := one_le_pow₀ w038255
  have w239942 : t ^ b ≤ (S.lam : ℝ) := by rw [h.num.lam]; exact Nat.le_ceil _
  have w667311 : (S.lam : ℝ) ≤ t ^ (b + 1) := by
    have hc : (S.lam : ℝ) < t ^ b + 1 := by rw [h.num.lam]; exact Nat.ceil_lt_add_one (by positivity)
    have hm : t ^ b * 2 ≤ t ^ b * t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : t ^ (b + 1) = t ^ b * t := pow_succ t b
    linarith
  have hp : (t ^ (b + 30)) ^ 10 ≤ J := by
    rw [← pow_mul, Nat.mul_comm]; exact h.w641148.w006057
  have hx : t ^ (b + 30) ≤ J ^ (1 / 10 : ℝ) := w240978 (by positivity) hp
  have w513829 : (0 : ℝ) < J := by linarith [h.w641148.w144903]
  refine ⟨w574991, (pow_le_pow_right₀ w038255 hb).trans w239942, ?_, hx, ?_⟩
  · have hm : (S.lam : ℝ) * t ^ 29 ≤ t ^ (b + 1) * t ^ 29 := mul_le_mul_of_nonneg_right w667311 (by positivity)
    have e : t ^ (b + 1) * t ^ 29 = t ^ (b + 30) := by ring
    linarith
  · have hle : J ≤ Real.exp t :=
      calc J = Real.exp (Real.log J) := (Real.exp_log w513829).symm
        _ ≤ Real.exp t := Real.exp_le_exp.2 h.w641148.w115411
    rw [Real.exp_neg]
    exact inv_anti₀ w513829 hle

end w439130.E.w816080
