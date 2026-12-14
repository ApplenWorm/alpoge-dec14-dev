module

public import P.M44698
import P.M27586

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace v767560
variable {X : Type*} [MetricSpace X] [v767560 X]

theorem w838677 (x y : X) (t : ℝ) : ∃ p : X, t ∈ Set.Icc (0:ℝ) 1 → ∀ z,
    dist z p ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
  w372068.w685202 x y t
def w281695 (x y : X) (t : ℝ) : X := (w838677 x y t).choose
def mid (x y : X) : X := w281695 x y (1 / 2)
theorem w773463 (x y z : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : dist z (w281695 x y t) ^ 2 ≤
    (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
  (w838677 x y t).choose_spec ht z
def w258758 (K : Set X) : Prop := ∀ x ∈ K, ∀ y ∈ K, ∀ t ∈ Set.Icc (0:ℝ) 1, w281695 x y t ∈ K
def w496661 (f : X → ℝ) : Prop :=
  ∀ x y, ∀ t ∈ Set.Icc (0:ℝ) 1, (1 - t) * f x + t * f y ≤ f (w281695 x y t)
structure w248633 (K : Set X) : Prop where
  closed : IsClosed K
  convex : w258758 K
  ne : K.Nonempty
def w901257 (x : ℕ → X) : ℕ → X
  | 0 => x 0
  | n + 1 => w281695 (w901257 x n) (x (n + 1)) (1 / (n + 2))
def w375085 (γ : ℝ≥0 → X) (c : ℝ) : Prop := ∀ s t, dist (γ s) (γ t) = c * |(s:ℝ) - t|
def w427330 (γ : ℝ≥0 → X) (n : X) : ℝ :=
  limUnder atTop fun t : ℝ≥0 => (dist (γ 0) (γ t) ^ 2 - dist n (γ t) ^ 2) / (2 * t)
end v767560

end w357961
