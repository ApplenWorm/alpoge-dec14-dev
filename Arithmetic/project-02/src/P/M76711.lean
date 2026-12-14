import P.M44601

open scoped NNReal
noncomputable section
namespace w439130.w906888.w565755.w569116
open w357961 w903466

namespace w098811

variable {X : Type*} [MetricSpace X] [w903466 X] [v767560 X]

theorem w228401 {h z V : X} {c : ℝ≥0} {κ : ℝ} (w827268 : (c + 2) * w225675 z ^ 2 - κ ≤ w530770 h z)
    (w223575 : dist h V ≤ c * w225675 z) (hzV : w530770 z V = 2 * w225675 z ^ 2 - κ) : dist h (c • z ⊞₂ V) ≤ 0 := by
  have hy := w828581 h (c • z) V
  rw [w659468] at hy
  have hn := w909958 (c • z) V
  rw [w889675, w126598] at hn
  have hsq : dist h V ^ 2 ≤ (c * w225675 z) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg w223575 2
  rw [v758105] at hsq
  have hd := v758105 h (c • z ⊞₂ V)
  have hc : (0 : ℝ) ≤ c := c.2
  have hle : dist h (c • z ⊞₂ V) ^ 2 ≤ 0 := by
    rw [hd, hn]; nlinarith
  nlinarith [dist_nonneg (x := h) (y := c • z ⊞₂ V)]

theorem w876936 {z V : X} {κ : ℝ} (w528567 : w530770 V V + 4 * w225675 z ^ 2 - 4 * w530770 z V = 2 * κ) :
    dist V ((2 : ℝ≥0) • z) = √(2 * κ) := by
  have hd := v758105 V ((2 : ℝ≥0) • z)
  rw [w889675, w659468, ← w206583, w044525 V z] at hd
  push_cast at hd
  rw [← Real.sqrt_sq dist_nonneg, hd, ← w528567]
  ring_nf

theorem w042148 (z V : X) (c : ℝ≥0) : dist (c • z ⊞₂ V) ((c + 2) • z) ≤ dist V ((2 : ℝ≥0) • z) := by
  rw [← w224828 c 2 z]
  simpa using w933315 (c • z) V (c • z) ((2 : ℝ≥0) • z)

end w098811

theorem w367732 : w098811 := by
  intro p _ _ W h z V c κ w827268 w223575 hzV w528567
  calc dist h ((c + 2) • z) ≤ dist h (c • z ⊞₂ V) + dist (c • z ⊞₂ V) ((c + 2) • z) := dist_triangle _ _ _
    _ ≤ 0 + dist V ((2 : ℝ≥0) • z) :=
        add_le_add (w098811.w228401 w827268 w223575 hzV) (w098811.w042148 z V c)
    _ = √(2 * κ) := by rw [zero_add, w098811.w876936 w528567]

end w439130.w906888.w565755.w569116
