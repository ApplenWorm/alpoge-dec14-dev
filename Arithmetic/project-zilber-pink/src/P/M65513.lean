import P.M39762
import P.M89270
import P.M44838
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w926680
open Matrix Complex
open W hiding v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473
open w964983 (w488775 v930430 w379299 v376252 w595371)
open Metric
theorem w815809 : w349292 := by
  unfold w349292 w278842
  intro N
  refine ⟨(N * N + N + 1) + (N * N + N + 8) + (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)), ?_⟩
  intro D X hn hS hX M Z y hT
  have w966046 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have w019127 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have h1b : (1 : ℝ) ≤ X + Z + 2 := by linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨P, hP⟩ := w525949 N D X hn hS hX Z y hT
    exact ⟨P, fun i => (hP i).trans (pow_le_pow_right₀ h1b (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))⟩
  · intro γ hγ w713276 h3
    have w579870 : 0 ≤ v974390 D y (v089970 γ y) := w801355 D hT.1 _
    constructor
    · have h := w080945 N D X hn hS hX M Z y hT γ hγ w713276 h3
      exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1b (Nat.le_add_left _ _)) w579870)
    · have h := w394211 N D X hn hS hX M Z y hT γ hγ w713276
      refine h.trans ?_
      have w477685 : (1 : ℝ) ≤ 1 + v974390 D y (v089970 γ y) := by linarith
      exact mul_le_mul (pow_le_pow_right₀ h1b (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
        (pow_le_pow_right₀ w477685 (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))) (by positivity) (by positivity)
end w581521.w926680
