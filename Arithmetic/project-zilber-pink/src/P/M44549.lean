module

public import P.M03765
import P.M08834

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

private theorem w456832 {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]
    (p q : PiLp 2 X) : dist p q ^ 2 = ∑ i, dist (p.ofLp i) (q.ofLp i) ^ 2 := by
  rw [PiLp.dist_eq_sum (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

instance {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, v767560 (X i)] :
    v767560 (PiLp 2 X) where
  w323410 x y := ⟨WithLp.toLp 2 fun i => v767560.mid (x.ofLp i) (y.ofLp i), fun z => by
    simp only [w456832, ← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => v767560.w283495 _ _ _⟩

def w016305 (_c : {c : ℝ // 0 < c}) (X : Type*) := X
instance (c : {c : ℝ // 0 < c}) (X : Type*) [MetricSpace X] : MetricSpace (w016305 c X) where
  dist x y := c.1 * dist (show X from x) (show X from y)
  dist_self x := mul_eq_zero_of_right _ (dist_self (α := X) x)
  dist_comm x y := congrArg (c.1 * ·) (dist_comm (α := X) x y)
  dist_triangle x y z := (mul_le_mul_of_nonneg_left (dist_triangle (α := X) x y z) c.2.le).trans_eq
    (mul_add _ _ _)
  eq_of_dist_eq_zero h := (dist_eq_zero (γ := X)).1 ((mul_eq_zero.1 h).resolve_left c.2.ne')

instance (c : {c : ℝ // 0 < c}) (X : Type*) [MetricSpace X] [v767560 X] :
    v767560 (w016305 c X) where
  toCompleteSpace := (completeSpace_congr (α := X) (β := w016305 c X) (e := Equiv.refl X)
    (AntilipschitzWith.isUniformEmbedding (K := ⟨c.1⁻¹, (inv_pos.2 c.2).le⟩)
      (.of_le_mul_dist fun x y => (inv_mul_cancel_left₀ c.2.ne' (dist x y)).ge)
      (LipschitzWith.of_dist_le_mul (K := ⟨c.1, c.2.le⟩) fun _ _ => le_rfl).uniformContinuous)).1
    inferInstance
  w323410 x y := ⟨v767560.mid (X := X) x y, fun z => by
    change (c.1 * _) ^ 2 ≤ ((c.1 * _) ^ 2 + (c.1 * _) ^ 2) / 2 - (c.1 * _) ^ 2 / 4
    nlinarith [mul_le_mul_of_nonneg_left (v767560.w283495 (X := X) x y z) (sq_nonneg c.1)]⟩

namespace v767560

theorem w879096 {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]
    [∀ i, v767560 (X i)]
    (x y : PiLp 2 X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (i : ι) :
    (w281695 x y t).ofLp i = w281695 (x.ofLp i) (y.ofLp i) t := by
  rw [← w606336.w465178 (p := WithLp.toLp 2 fun j => w281695 (x.ofLp j) (y.ofLp j) t)
    ht fun z => by
      simp only [w456832, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun j _ => w773463 _ _ _ ht]

theorem w057232 (c : {c : ℝ // 0 < c}) {X : Type*} [MetricSpace X] [v767560 X] (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : w281695 (X := w016305 c X) x y t = w281695 (X := X) x y t :=
  (w606336.w465178 (X := w016305 c X) ht fun z => by
    change (c.1 * _) ^ 2 ≤ (1 - t) * (c.1 * _) ^ 2 + t * (c.1 * _) ^ 2 - t * (1 - t) * (c.1 * _) ^ 2
    nlinarith [mul_le_mul_of_nonneg_left (w773463 (X := X) x y z ht) (sq_nonneg c.1)]).symm

end v767560

end w357961
