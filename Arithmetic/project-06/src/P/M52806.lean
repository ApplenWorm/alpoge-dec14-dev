import P.M77537

namespace w439130.w906888
open NumberField Module

private lemma w992759 (B : ℕ) {d : ℝ} (hd : 1 ≤ d) :
    (1 + Real.log d) ^ B ≤ B.factorial * (Real.exp 1 * d) := by
  have hy : 0 ≤ 1 + Real.log d := by linarith [Real.log_nonneg hd]
  have h := Real.pow_div_factorial_le_exp _ hy B
  rw [Real.exp_add, Real.exp_log (by linarith), div_le_iff₀ (by positivity)] at h
  linarith

theorem w460597 : w593466 := by
  intro B F _ _
  set d : ℝ := (finrank ℚ F : ℝ) with w760176
  set L : ℝ := Real.log |(discr F : ℝ)| with w298899
  have w110546 : (1 : ℝ) ≤ d := by
    rw [w760176]; exact_mod_cast Module.finrank_pos
  have hL : 0 ≤ L := by
    apply Real.log_nonneg
    have h0 : (discr F : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero F
    have : (1 : ℝ) ≤ |((discr F : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (by exact_mod_cast h0)
    exact this
  have w718289 : d ≤ 2 * (1 + L) := w989390 F
  have w462571 := w992759 B w110546
  have he := Real.exp_one_lt_d9
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hf : (0 : ℝ) ≤ B.factorial := Nat.cast_nonneg _
  have hr : 0 ≤ 1 + L / d := by positivity
  have key : (1 + L / d) * d = d + L := by field_simp
  unfold v088870 w836812
  rw [← w760176, ← w298899]
  push_cast
  have one : 1 ≤ (1 + Real.log d) ^ B := one_le_pow₀ (by linarith [Real.log_nonneg w110546])
  have hq : 0 ≤ L / d := by positivity
  calc (B : ℝ) * ((1 + Real.log d) ^ B + L / d) ≤ B * (1 + Real.log d) ^ B * (1 + L / d) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith) hB
    _ ≤ B * (B.factorial * (Real.exp 1 * d)) * (1 + L / d) := by gcongr
    _ = B * B.factorial * Real.exp 1 * (d + L) := by rw [← key]; ring
    _ ≤ B * B.factorial * 3 * (3 * (1 + L)) := by
        have hBf : 0 ≤ (B : ℝ) * B.factorial := mul_nonneg hB hf
        gcongr
        · linarith
        · linarith
    _ = 9 * B * B.factorial * (1 + L) := by ring

end w439130.w906888
