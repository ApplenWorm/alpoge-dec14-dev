module

public import P.M49856
public import P.M99431

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField PowerSeries WeierstrassCurve
open scoped Classical

def w492624 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) (j₀ : ℤ) (p : ℕ)
    (T : (w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).toAffine.Point),
    j₀ = 0 ∨ j₀ = 1728 → p.Prime → w.valuation K (6 : K) = 1 →
    (∀ k : ℕ, 0 < k → k < p → ∃ y : K⟦X⟧, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K y ∧
      ∀ n, w.valuation K (coeff n y) ≤ 1) →
    ∃ G : K⟦X⟧, w213862 (w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries K)) p T =
      HahnSeries.ofPowerSeries ℤ K G ∧ ∀ n, w.valuation K (coeff n G) ≤ 1

def w253213 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (j₀ : ℤ) (u : K) (φ ψ : K⟦X⟧), j₀ = 0 ∨ j₀ = 1728 →
    u ≠ 0 → w650034 (j₀ : K) u φ → constantCoeff ψ = 0 → PowerSeries.subst φ ψ = X →
      w650034 (j₀ : K) u⁻¹ ψ

def w060069 : Prop :=
  w864759 → w954536 → w613502 → w574547 → w258807 →
    w782708 → w492624 → w253213 → w413992

end w387988
