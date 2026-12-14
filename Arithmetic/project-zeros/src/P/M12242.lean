module

public import Mathlib

@[expose] public section

namespace w883580

open Real MeasureTheory Filter

noncomputable def w943886 (X : ℝ) : ℝ :=
  ∑ p ∈ Finset.Ioc 0 ⌊X⌋₊ with p.Prime, log p * log (X / p)

def w513357 (δ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ x in atTop, ∃ x' ≥ 2 * x,
    ∫ X in x..x', (w943886 X - X) / X ^ 2 ≤ C * x ^ (-δ)

noncomputable def w254366 (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, (w943886 (exp u) * exp (-u) - 1)

end w883580
