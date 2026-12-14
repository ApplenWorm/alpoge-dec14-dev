module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

class v767560 (X : Type*) [MetricSpace X] : Prop extends CompleteSpace X where
  w323410 : ∀ x y : X, ∃ m : X, ∀ z,
    dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4

end w357961
