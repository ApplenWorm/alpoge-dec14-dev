module

public import P.M12242
public import P.M30865

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology

noncomputable def w155627 (y : ℝ) : ℝ :=
  (1 - (max (1 - y) 0) ^ 4) / y

noncomputable def w873176 (y : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..y, w155627 u

def w598519 (δ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ x in atTop, ∃ x' ≥ 2 * x, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
    ∑ p ∈ S, Real.log p *
        (w873176 (x / p) / x - w873176 (x' / p) / x') ≤
      4 * Real.log (x' / x) + C * x ^ (-δ)

def w870938 (δ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ x in atTop, ∃ x' ≥ 2 * x, ∃ Z ≥ x' ^ 2,
    ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, Real.log p *
        (w873176 (x / p) / x - w873176 (x' / p) / x') ≤
      4 * Real.log (x' / x) + C * x ^ (-δ)

noncomputable def w630800 : ℝ → ℝ :=
  w197371 ![12, -24, 12] ![1, 2, 3] w254366

end w883580
