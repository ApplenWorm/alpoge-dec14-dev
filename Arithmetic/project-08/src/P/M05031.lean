module
public import P.M49856
public import P.M83332

@[expose] public section

namespace w387988

open w351061 PowerSeries WeierstrassCurve
open scoped Classical

noncomputable abbrev w529820 (K : Type) [Field K] (j₀ : ℤ) :
    WeierstrassCurve (LaurentSeries K) :=
  w362772 j₀ (HahnSeries.single 1 1 : LaurentSeries K)

def w614140 {K : Type} [Field K] (p : ℕ) (j₀ : ℤ)
    (T : (w529820 K j₀).toAffine.Point) (φ : K⟦X⟧) : Prop :=
  constantCoeff φ = 0 ∧ ∀ μ : ℕ, ∃ g : K⟦X⟧,
    w213862 (w529820 K j₀) p T - j₀ -
        Polynomial.aeval (w420111 (w529820 K j₀) - j₀) (trunc μ φ) =
      (w420111 (w529820 K j₀) - j₀) ^ μ * HahnSeries.ofPowerSeries ℤ K g

def w994546 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (W : WeierstrassCurve K) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 5 ≤ p → addOrderOf T = p →
      (w955988 W p T).Δ * (∏ k ∈ Finset.Ico 1 p, w526547 W ((k • T).xRep 0)) ^ 2 =
        W.Δ ^ p

def w387516 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (j₀ : ℤ) (p : ℕ)
    (T : (w529820 K j₀).toAffine.Point) (x₁ : K⟦X⟧), p.Prime → 5 ≤ p →
    addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
      ∃ T₀ : (w362772 j₀ (0 : K)).toAffine.Point, addOrderOf T₀ = p ∧
        ∀ k : ℕ, 0 < k → k < p → ∃ x : K⟦X⟧,
          (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K x ∧ constantCoeff x = (k • T₀).xRep 0

def w679976 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T₀ : (w362772 j₀ (0 : K)).toAffine.Point), p.Prime → 5 ≤ p → w036597 p j₀ a b l θ →
    addOrderOf T₀ = p → (l • T₀).xRep 0 = w551388 j₀ θ (T₀.xRep 0) →
      w213862 (w362772 j₀ (0 : K)) p T₀ = j₀

def w760786 : Prop := w994546 → w679976

def w681416 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (w529820 K j₀).toAffine.Point) (x₁ w777010 : K⟦X⟧), p.Prime → 5 ≤ p →
    w036597 p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K w777010 →
    constantCoeff w777010 = w551388 j₀ θ (constantCoeff x₁) →
    (∀ k : ℕ, 0 < k → k < p → ∃ x : K⟦X⟧, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K x) →
      ∃ J : K⟦X⟧, w213862 (w529820 K j₀) p T = HahnSeries.ofPowerSeries ℤ K J ∧
        rescale (if j₀ = 1728 then -1 else θ) J = J

def w871115 : Prop :=
  w939640 → w231652 → w681416

def w901699 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (w529820 K j₀).toAffine.Point) (x₁ w777010 : K⟦X⟧), p.Prime → 5 ≤ p →
    w036597 p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K w777010 →
    constantCoeff w777010 = w551388 j₀ θ (constantCoeff x₁) →
      ∃ φ : K⟦X⟧, w614140 p j₀ T φ

def w044842 : Prop :=
  w387516 → w681416 → w679976 → w901699

def w096269 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (w529820 K j₀).toAffine.Point) (x₁ w777010 : K⟦X⟧) (φ : K⟦X⟧), p.Prime → 5 ≤ p →
    w036597 p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K w777010 →
    constantCoeff w777010 = w551388 j₀ θ (constantCoeff x₁) → w614140 p j₀ T φ →
      w057407 p j₀ (coeff 1 φ)

def w987870 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : K)
    (T : (w529820 K j₀).toAffine.Point) (x₁ w777010 : K⟦X⟧) (φ : K⟦X⟧), p.Prime → 5 ≤ p →
    w036597 p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ K x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K w777010 →
    constantCoeff w777010 = w551388 j₀ θ (constantCoeff x₁) → w614140 p j₀ T φ →
      w650034 (j₀ : K) (coeff 1 φ) φ

def w579159 : Prop :=
  w901699 → w096269 → w987870 → w782708

def w164088 : Prop := w177429 → w994546

end w387988
