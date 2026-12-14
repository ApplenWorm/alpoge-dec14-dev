import P.M00167

namespace w595962

open w242173.K Height Module

def w545929 (g N c : ℕ) : Prop := ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (Ω : Matrix (Fin g) (Fin g) ℂ)
  (a : V (Fin g)) y x w, w421579 Ω → v760179 i y (w071700 N Ω) → v760179 i x (v779970 N Ω a) →
    v760179 i w (v466447 N Ω a) → (g + 1) * logHeight x + logHeight y ≤ logHeight w + c * finrank ℚ L

def w950587 : Prop := ∃ c : ℕ → ℕ → ℕ, Computable₂ c ∧ ∀ g N : ℕ, 2 * w493923 g ≤ N → 4 ∣ N → w545929 g N (c g N)

end w595962
