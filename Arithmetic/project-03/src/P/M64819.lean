module
public import P.M97282

@[expose] public section

noncomputable section
namespace w439130.v447140

def w393427 (c : Fin 4 → ℤ) : Polynomial ℂ :=
  Polynomial.C (c 0 : ℂ) * Polynomial.X ^ 3 + Polynomial.C (c 1 : ℂ) * Polynomial.X ^ 2 +
    Polynomial.C (c 2 : ℂ) * Polynomial.X + Polynomial.C (c 3 : ℂ)

def w290483 (β w214124 : ℝ) : Prop :=
  ∀ (c : Fin 4 → ℤ) (α : ℝ) (x y : ℤ), c 0 ≠ 0 → (∀ u v : ℤ, v ≠ 0 → w931733 c u v ≠ 0) →
    (c 0 : ℝ) * α ^ 3 + c 1 * α ^ 2 + c 2 * α + c 3 = 0 → |α| ≤ 1 → 0 < y →
    15 * (w393427 c).mahlerMeasure * max 1 w214124 ≤ y →
      ((w393427 c).mahlerMeasure * y) ^ (-w316110 β) / 150 < |α - x / y|

def w186674 : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ w214124 : ℝ, w290483 β w214124

def w105740 (w214124 : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 6 - Real.sqrt 30 → w290483 (1 / ((n : ℝ) + 1)) (w214124 n)

end w439130.v447140
