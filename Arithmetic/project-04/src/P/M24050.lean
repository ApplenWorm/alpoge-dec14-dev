module
public import P.M71087

@[expose] public section

namespace w351061

open NumberField Real Module

def w725609 (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + ε) * (w647290 x + log |(discr F : ℝ)| / d) + C

def w162257 : Prop := ∀ ε > 0, ∀ d, ∃ C, w725609 d ε C

def w253360 : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ d n : ℕ, w725609 d (1 / (n + 1)) (C d n)

end w351061
