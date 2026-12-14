module
public import P.M94392

@[expose] public section

namespace w439130.w409989

private lemma w808581 (n : ℕ) :
    (n : ℝ) ^ n ≤ Real.exp n * n.factorial := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  exact (div_le_iff₀ hf).1 (Real.pow_div_factorial_le_exp _ n.cast_nonneg n)

theorem w671244 : w461056 := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.log_le_log (pow_pos hpos n) (w808581 n)
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hf.ne', Real.log_exp] at h
  linarith

end w439130.w409989
