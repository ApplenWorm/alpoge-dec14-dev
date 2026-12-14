module
public import P.M66928
public import P.M92204
public import P.M77767
public import P.M34074
public import P.M57187
public import P.M56232
public import P.M29611
public import P.M26981

@[expose] public section

namespace w387988

open w351061 Real

private lemma w290694 : Nat.log 2 w033857 = 47 := by
  apply Nat.log_eq_of_pow_le_of_lt_pow <;> norm_num [w033857]

private lemma w761370 : w246026 w033857 = 186 := by
  rw [w246026, w290694]

theorem w007379 : w389280 := by
  have hC : 1 ≤ w033857 := by norm_num [w033857]
  have w480175 : w471989 (w246026 w033857) :=
    w249479 w033857 hC w999337 w115902
      w908605 w489310 w747067 w654222
  intro M w hM hw hinv m γ hγ
  have h := w480175 M w hM hw hinv m γ hγ
  rw [w761370] at h
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have w463900 : 0 ≤ log (2 * (M : ℝ)) := Real.log_nonneg (by linarith)
  have hsq : 0 ≤ (M : ℝ) ^ 2 * log (2 * M) := mul_nonneg (by positivity) w463900
  have : ((186 : ℕ) : ℝ) * (M : ℝ) ^ 2 * log (2 * M) ≤ 200 * (M : ℝ) ^ 2 * log (2 * M) := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) hsq
  linarith

end w387988
