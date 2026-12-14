module

public import Mathlib.NumberTheory.NumberField.DedekindZeta

@[expose] public section

namespace w883580

open NumberField

def w937773 (K : Type*) [Field K] [NumberField K] (σ₀ : ℝ) : Prop :=
  ∃ Z : ℂ → ℂ, DifferentiableOn ℂ Z {s : ℂ | σ₀ < s.re} ∧
    (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta K s) ∧
    ∀ s : ℂ, σ₀ < s.re → Z s ≠ 0

def w697485 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], w937773 K (1 / 2)

end w883580
