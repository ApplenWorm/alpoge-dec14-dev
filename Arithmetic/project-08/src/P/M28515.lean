module

public import P.M10674
public import P.M44549

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w903466
theorem w345123 {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X] [w903466 X]
    [v767560 X] {C : Set E} (hC : ∀ (a : ℝ≥0), ∀ v ∈ C, (a : ℝ) • v ∈ C) (hC' : ∀ v ∈ C, ∀ w ∈ C, v + w ∈ C)
    {f : E → X} (hf : ∀ v ∈ C, ∀ w ∈ C, dist (f v) (f w) = dist v w) (h0 : f 0 = 0) {v w : E} (w573381 : v ∈ C)
    (hw : w ∈ C) : f (v + w) = f v ⊞₂ f w ∧ w530770 (f v) (f w) = inner ℝ v w ∧
      ∀ a : ℝ≥0, f ((a : ℝ) • v) = a • f v := by
  have hz : (0 : E) ∈ C := by simpa using hC 0 v w573381
  have hn : ∀ u ∈ C, w225675 (f u) = ‖u‖ := fun u hu => by rw [w225675, ← h0, hf u hu 0 hz, dist_zero_right]
  have hi : ∀ u ∈ C, ∀ u' ∈ C, w530770 (f u) (f u') = inner ℝ u u' := fun u hu u' hu' => by
    rw [w530770, hn u hu, hn u' hu', hf u hu u' hu', dist_eq_norm, norm_sub_sq_real]; ring
  have hvw := hC' v w573381 w hw
  have hb : w225675 (f v ⊞₂ f w) ^ 2 = ‖v + w‖ ^ 2 := by
    rw [w909958, hn v w573381, hn w hw, hi v w573381 w hw, norm_add_sq_real]; ring
  refine ⟨w966426 (le_of_sq_le_sq (by rw [hb, hn _ hvw]) (w603083 _)) (le_of_eq ?_), hi v w573381 w hw, fun a => ?_⟩
  · rw [hb, hi _ hvw v w573381, hi _ hvw w hw, ← inner_add_right, real_inner_self_eq_norm_sq]
  · refine eq_of_dist_eq_zero ((pow_eq_zero_iff two_ne_zero).1 ?_)
    rw [v758105, w889675, w659468, hn _ (hC a v w573381), hn v w573381, hi _ (hC a v w573381) v w573381, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg a.coe_nonneg]
    ring
end w903466

end w357961
