module
public import P.M17103

public section

namespace w439130.w859866.w451509

theorem w879242 : w329392 := by
  intro d H A n
  have hH : Real.log (H : ℝ) ≤ (H : ℝ) := Real.log_le_self (Nat.cast_nonneg H)
  have w463900 : 0 ≤ Real.log (H : ℝ) := Real.log_natCast_nonneg H
  have hA : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hn : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  have w354342 : ((d : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * A * (1 + Real.log H) ≤ ((d * A * (1 + H) : ℕ) : ℝ) := by
    push_cast
    have hy : 0 ≤ (A : ℝ) * (1 + Real.log H) := by positivity
    calc ((d : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * A * (1 + Real.log H)
        = ((d : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * ((A : ℝ) * (1 + Real.log H)) := by ring
      _ ≤ (d : ℝ) * ((A : ℝ) * (1 + Real.log H)) := mul_le_mul_of_nonneg_right (by linarith) hy
      _ ≤ (d : ℝ) * ((A : ℝ) * (1 + (H : ℝ))) := by gcongr
      _ = (d : ℝ) * A * (1 + H) := by ring
  calc Real.exp (((d : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * A * (1 + Real.log H))
      ≤ Real.exp ((d * A * (1 + H) : ℕ) : ℝ) := Real.exp_le_exp.mpr w354342
    _ = Real.exp 1 ^ (d * A * (1 + H)) := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ (3 : ℝ) ^ (d * A * (1 + H)) :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) _
    _ = ((3 ^ (d * A * (1 + H)) : ℕ) : ℝ) := by push_cast; rfl

end w439130.w859866.w451509
