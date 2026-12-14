module
public import P.M17103

@[expose] public section

namespace w439130.w859866.w451509

open Real

namespace w786600

theorem w752241 {H : ℝ} (hH : 2 ≤ H) : 1 + log H ≤ 3 * log H := by
  have h2 : log 2 ≤ log H := Real.log_le_log (by norm_num) hH
  have h2' := Real.log_two_gt_d9
  linarith

theorem w988879 {q A n : ℕ} {H : ℝ} (hH : 2 ≤ H) :
    ((q : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * A * (1 + log H) ≤ ((3 * q * A : ℕ) : ℝ) * log H := by
  have hL := w752241 hH
  have w463900 : 0 ≤ log H := Real.log_nonneg (by linarith)
  have hpos : 0 ≤ 1 + log H := by linarith
  have hinv : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  calc ((q : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * A * (1 + log H) ≤ q * A * (1 + log H) := by
        gcongr
        linarith
    _ ≤ q * A * (3 * log H) := by gcongr
    _ = ((3 * q * A : ℕ) : ℝ) * log H := by push_cast; ring

end w786600

open w786600 in
theorem w256926 : w786600 := by
  intro q H A n hH
  have w837062 : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have w740734 : (0 : ℝ) < H := by linarith
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos w740734, mul_comm (log (H : ℝ))]
  exact Real.exp_le_exp.mpr (w988879 w837062)

end w439130.w859866.w451509
