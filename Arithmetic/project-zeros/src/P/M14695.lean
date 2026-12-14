module

public import P.M98918

@[expose] public section

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace w357961
namespace v767560
variable {X : Type*} [MetricSpace X] {γ : ℝ≥0 → X} {c : ℝ}

variable [v767560 X]

theorem w498186 (γ : ℝ≥0 → X) (s : ℝ≥0) : w496661 fun n => w333742 γ n s := by
  intro x y t ht
  have w621878 := w773463 x y (γ s) ht
  have w846707 : 0 ≤ t := ht.1
  have w038255 : 0 ≤ 1 - t := by linarith [ht.2]
  have hk : 0 ≤ t * (1 - t) * dist x y ^ 2 := by positivity
  simp only [w333742]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [dist_comm x, dist_comm y, dist_comm (w281695 x y t)]
  nlinarith

theorem w375085.w472059 (h : w375085 γ c) : w496661 (w427330 γ) := by
  intro x y t ht
  have hl := ((h.w071807 x).const_mul (1 - t)).add ((h.w071807 y).const_mul t)
  exact le_of_tendsto_of_tendsto' hl (h.w071807 (w281695 x y t))
    fun s => w498186 γ s x y t ht

end v767560
end w357961
