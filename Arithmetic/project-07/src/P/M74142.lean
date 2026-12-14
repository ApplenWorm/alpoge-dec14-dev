module

public import P.M75561
public import P.M17947

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w632416.w991076 {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] (p p' y y' : X) :
    w530770 y y' - √(dist p p' ^ 2 + w225675 y ^ 2 - 2 * (w530770 p' y - w530770 p y)) * w225675 y' ≤ w530770 p' y' - w530770 p y' := by
  have w305471 : dist (p ⊞₂ y) p' ≤ √(dist p p' ^ 2 + w225675 y ^ 2 - 2 * (w530770 p' y - w530770 p y)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := w828581 p' p y
    rw [v758105, v758105, w909958, w044525 _ p', w044525 p p']
    linarith
  have h₁ := (w000746 y' _ _).trans (mul_le_mul_of_nonneg_left w305471 (w603083 y'))
  have h₂ := w828581 y' p y
  rw [w044525 y y', w044525 p' y', w044525 p y']
  linarith

namespace w569116
variable (c : w569116 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)

def w028214 (z z' : M.F) (q : ℕ) : ℝ := w530770 (w459726 z' q) (c.w324956 g hg q) - w530770 (w459726 z q) (c.w324956 g hg q)

theorem w338947 (z z' : M.F) :
    Tendsto (fun q : ℕ => c.w028214 hg z z' q / q) atTop (𝓝 (c.v748064 g z' - c.v748064 g z)) := by
  simpa only [w028214, ← sub_div, sub_sub_sub_cancel_right] using (c.w596960 hg z').sub (c.w596960 hg z)
end w569116

theorem w632416.w140063 {u v : ℕ → ℝ} {a b : ℝ} (hu : Tendsto (fun q : ℕ => u q / q) atTop (𝓝 a))
    (w573381 : Tendsto (fun q : ℕ => v q / q) atTop (𝓝 b)) (h : ∀ q, u q ≤ v q) : a ≤ b :=
  le_of_tendsto_of_tendsto' hu w573381 fun q => div_le_div_of_nonneg_right (h q) q.cast_nonneg

theorem w632416.w559305 (a : ℝ) : Tendsto (fun q : ℕ => q * a / q) atTop (𝓝 a) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  rw [mul_div_cancel_left₀ _ (by positivity)]

theorem w632416.w981171 (q : ℕ) (a b : ℝ) : √q * a * (√q * b) = q * (a * b) := by
  rw [mul_mul_mul_comm, Real.mul_self_sqrt q.cast_nonneg]

end w904492
end w357961
