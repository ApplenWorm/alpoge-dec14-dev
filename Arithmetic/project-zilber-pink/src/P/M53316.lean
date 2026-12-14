module

public import P.M03765
import P.M17783

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace v767560
variable {X : Type*} [MetricSpace X] [v767560 X]

theorem w615601 (K : Set X) (x : X) : ∃ p : X, w248633 K →
    p ∈ K ∧ ∀ y ∈ K, dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2 :=
  w449347.w615601 K x
def proj (K : Set X) (x : X) : X := (w615601 K x).choose
theorem w347074 {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) [Nonempty X] : ∃ b : X,
    (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 → ∀ z,
      dist z b ^ 2 + ∑ i ∈ s, w i * dist b (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
  w449347.w347074 s w x
def w831868 {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) [Nonempty X] : X :=
  (w347074 s w x).choose
structure w063982 {r : Type} [DecidableEq r] (K : Finset r → Set X) : Prop where
  cc : ∀ S, w248633 (K S)
  inter : ∀ S T, K S ∩ K T = K (S ∩ T)
  w441289 : ∀ S T, ∀ y ∈ K T, proj (K S) y ∈ K (S ∩ T)
end v767560

end w357961
