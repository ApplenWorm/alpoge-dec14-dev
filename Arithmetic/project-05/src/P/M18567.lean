module
public import P.M08967

@[expose] public section

namespace w439130.w859866

namespace w769351

theorem w622466 (m : ℕ) : (1 : ℝ) ≤ (w351061.w856042 m : ℝ) := by
  have h : 0 < w351061.w856042 m := by
    unfold w351061.w856042
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  exact_mod_cast h

theorem w397866 {E c H R : ℝ} (hE : 0 ≤ E) (hc : 0 ≤ c) (hH : 0 < H) (hR : 1 ≤ R)
    (w706694 : c ≤ Real.log H → E * Real.log H ≤ Real.log R) :
    Real.exp (-(E * c)) * H ^ E ≤ R := by
  rw [Real.rpow_def_of_pos hH, ← Real.exp_add]
  by_cases w702812 : c ≤ Real.log H
  · calc Real.exp (-(E * c) + Real.log H * E) ≤ Real.exp (Real.log R) := by
          apply Real.exp_le_exp.mpr
          have := w706694 w702812
          nlinarith [mul_nonneg hE hc]
      _ = R := Real.exp_log (by linarith)
  · calc Real.exp (-(E * c) + Real.log H * E) ≤ Real.exp 0 := by
          apply Real.exp_le_exp.mpr
          nlinarith [mul_le_mul_of_nonneg_left (le_of_lt (not_le.mp w702812)) hE]
      _ = 1 := Real.exp_zero
      _ ≤ R := hR

end w769351

open w769351 in
theorem w830871 : w769351 := by
  intro n δ A hn hδ hA w706694 g w795580 hsep B hB a b hab w713276
  have hb : b ≠ 0 := left_ne_zero_of_mul w713276
  have hb1 : (1 : ℝ) ≤ |(b : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hb
  have hH : 0 < max |(a : ℝ)| |(b : ℝ)| := lt_of_lt_of_le one_pos (hb1.trans (le_max_right _ _))
  have hB0 : 0 ≤ B := (Real.log_nonneg (le_max_left 1 _)).trans (hB 0)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hE : 0 ≤ (n : ℝ) - 1 - δ := by linarith
  have hc : 0 ≤ A * (1 + B) := mul_nonneg hA (by linarith)
  have key := w397866 hE hc hH (w622466 _)
    (w706694 g w795580 hsep B hB a b hab w713276)
  simpa only [mul_assoc] using key

end w439130.w859866
