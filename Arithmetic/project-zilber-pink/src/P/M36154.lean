module
public import P.M24752

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.w094936
open w357961 w357961.w080701 w903466

theorem w532369 {T k q : ℝ} (hT : 100 ≤ T) (w532320 : 0 ≤ k) (hk : k ≤ T ^ 61) (w190203 : 0 ≤ q) (hq : q ≤ T) :
    Real.log (1 + (k + 2 + q)) ≤ T ^ 2 := by
  have w857782 : 1 ≤ T := by linarith
  have w091767 : T ≤ T ^ 61 := le_self_pow₀ w857782 (by norm_num)
  have h1 : 1 + (k + 2 + q) ≤ T ^ 62 := by
    have he : T ^ 62 = T * T ^ 61 := by ring
    rw [he]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ T - 1 by linarith) (show (0 : ℝ) ≤ T ^ 61 - T by linarith)]
  have hpos : 0 < 1 + (k + 2 + q) := by linarith
  have w154330 : Real.log T ≤ T := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc Real.log (1 + (k + 2 + q)) ≤ Real.log (T ^ 62) := Real.log_le_log hpos h1
    _ = 62 * Real.log T := by rw [Real.log_pow]; norm_num
    _ ≤ 62 * T := by linarith
    _ ≤ T ^ 2 := by nlinarith

end w883580.w094936
