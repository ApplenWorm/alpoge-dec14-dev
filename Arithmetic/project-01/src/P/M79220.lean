import Mathlib
import P.M83901

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.I.w620821

open Metric

def w534779 : Prop :=
  ∀ (f : ℂ → ℂ) (K : ℝ), DifferentiableOn ℂ f v017302 → (∀ u ∈ v017302, f (u + 1) = f u) →
    (∀ u ∈ v017302, |u.re| ≤ 1 → ‖f u‖ ≤ K) →
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ ∀ u ∈ v017302, g (w221971 u) = f u

end w099071.I.w620821
