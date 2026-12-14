module

public import P.M03765

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w606336
open v767560

theorem w465178 {X : Type*} [MetricSpace X] [v767560 X] {x y p : X} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ z, dist z p ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2) :
    p = w281695 x y t := by
  have ht' : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  refine w626702 ht (abs_le_of_sq_le_sq' ?_ (mul_nonneg ht.1 dist_nonneg)).2
    (abs_le_of_sq_le_sq' ?_ (mul_nonneg ht' dist_nonneg)).2
  · have hx := h x
    rw [dist_self] at hx
    exact hx.trans_eq (by ring)
  · have hy := h y
    rw [dist_self, dist_comm y p, dist_comm y x] at hy
    exact hy.trans_eq (by ring)

end w357961.w606336
