module
public import P.M49856

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField PowerSeries WeierstrassCurve
open scoped Classical

def w885826 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (j₀ a b : ℤ) (l : ℕ)
    (θ t₀ : L) (p : ℕ) (T : (w362772 j₀ t₀).toAffine.Point)
    (P₀ : (w362772 j₀ (0 : L)).toAffine.Point), p.Prime → 5 ≤ p → w036597 p j₀ a b l θ →
    w.valuation L (6 * p : L) = 1 → w.valuation L t₀ < 1 → addOrderOf T = p →
    addOrderOf P₀ = p → (l • P₀).xRep 0 = w551388 j₀ θ (P₀.xRep 0) →
    (∀ k : ℕ, 0 < k → k < p → w.valuation L ((k • P₀).xRep 0) ≤ 1 ∧
      w.valuation L ((k • T).xRep 0 - (k • P₀).xRep 0) < 1) →
    (∀ k : ℕ, 0 < k → k < p →
      w.valuation L (((w362772 j₀ (0 : L)).preΨ p).derivative.eval ((k • P₀).xRep 0)) = 1) →
      ∃ (u : L) (φ : L⟦X⟧), w057407 p j₀ u ∧ w650034 (j₀ : L) u φ ∧ ∀ μ : ℕ,
          w.valuation L (coeff μ φ) ≤ 1 ∧ w.valuation L (w213862 (w362772 j₀ t₀) p T - j₀ -
            (trunc μ φ).eval (w420111 (w362772 j₀ t₀) - j₀)) ≤
              w.valuation L (w420111 (w362772 j₀ t₀) - j₀) ^ μ

def w528934 : Prop :=
  w231652 → w258807 → w782708 → w413992 → w885826

end w387988
