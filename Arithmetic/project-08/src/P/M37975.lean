module
public import P.M05031

@[expose] public section

namespace w387988

open w351061 PowerSeries WeierstrassCurve
open scoped Classical

def w476456 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T₀ : (w362772 j₀ (0 : K)).toAffine.Point), p.Prime → 5 ≤ p → w036597 p j₀ a b l θ →
    addOrderOf T₀ = p → (l • T₀).xRep 0 = w551388 j₀ θ (T₀.xRep 0) →
      ∃ θ' : K, (j₀ = 1728 ∧ θ' ^ 2 + 1 = 0 ∧
          (w955988 (w362772 j₀ (0 : K)) p T₀).c₄ = (a + b * θ') ^ 4 * 1296 ∧
          (w955988 (w362772 j₀ (0 : K)) p T₀).c₆ = 0) ∨
        (j₀ = 0 ∧ θ' ^ 2 + θ' + 1 = 0 ∧ (w955988 (w362772 j₀ (0 : K)) p T₀).c₄ = 0 ∧
          (w955988 (w362772 j₀ (0 : K)) p T₀).c₆ = (a + b * θ') ^ 6 * 46656)

def w389861 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (w529820 K j₀).toAffine.Point) (x₁ w777010 : K⟦X⟧), p.Prime → 5 ≤ p →
    w036597 p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K w777010 →
    constantCoeff w777010 = w551388 j₀ θ (constantCoeff x₁) →
    (∀ k : ℕ, 0 < k → k < p → ∃ x : K⟦X⟧, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K x) →
      ∃ C A : K⟦X⟧, (w955988 (w529820 K j₀) p T).c₄ =
          HahnSeries.ofPowerSeries ℤ K C ∧
        (w955988 (w529820 K j₀) p T).c₆ = HahnSeries.ofPowerSeries ℤ K A ∧
        (j₀ = 1728 → (p : K) * 1296 ^ 2 * coeff 1 A = constantCoeff C ^ 2 * 46656) ∧
        (j₀ = 0 → (p : K) * 46656 * coeff 1 C = constantCoeff A * 1296)

def w650476 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (w529820 K j₀).toAffine.Point) (x₁ w777010 : K⟦X⟧), p.Prime → 5 ≤ p →
    w036597 p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K w777010 →
    constantCoeff w777010 = w551388 j₀ θ (constantCoeff x₁) →
      ∃ (C A : K⟦X⟧) (θ' : K), (w955988 (w529820 K j₀) p T).c₄ =
          HahnSeries.ofPowerSeries ℤ K C ∧
        (w955988 (w529820 K j₀) p T).c₆ = HahnSeries.ofPowerSeries ℤ K A ∧
        ((j₀ = 1728 ∧ θ' ^ 2 + 1 = 0 ∧ constantCoeff C = (a + b * θ') ^ 4 * 1296 ∧
            constantCoeff A = 0 ∧ (p : K) * 1296 ^ 2 * coeff 1 A = constantCoeff C ^ 2 * 46656) ∨
          (j₀ = 0 ∧ θ' ^ 2 + θ' + 1 = 0 ∧ constantCoeff C = 0 ∧
            constantCoeff A = (a + b * θ') ^ 6 * 46656 ∧
            (p : K) * 46656 * coeff 1 C = constantCoeff A * 1296))

def w377023 : Prop :=
  w387516 → w476456 → w389861 → w650476

def w891483 : Prop :=
  w994546 → w650476 → w096269

def w436270 : Prop := w113605 → w476456

end w387988
