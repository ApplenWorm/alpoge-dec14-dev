module
public import P.M05031
public import P.M14780
public import P.M87500

@[expose] public section

namespace w387988

open w351061 PowerSeries WeierstrassCurve Filter Topology
open scoped Classical

def w921022 : Prop :=
  ∀ (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : ℂ) (T : (w529820 ℂ j₀).toAffine.Point)
    (x₁ w777010 : ℂ⟦X⟧) (φ : ℂ⟦X⟧), p.Prime → 5 ≤ p →
    w036597 p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ w777010 →
    constantCoeff w777010 = w551388 j₀ θ (constantCoeff x₁) → w614140 p j₀ T φ →
      w650034 (j₀ : ℂ) (coeff 1 φ) φ

def w280148 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [Countable K], Nonempty (K →+* ℂ)

def w212615 : Prop :=
  w280148 → w921022 → w987870

def w103207 : Prop :=
  ∀ (j₀ : ℤ) (p : ℕ) (T : (w529820 ℂ j₀).toAffine.Point) (x₁ : ℂ⟦X⟧),
    j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p → addOrderOf T = p →
    T.xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ x₁ →
      ∀ k : ℕ, 0 < k → k < p → ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧
        (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ (w186983 f)

def w613939 : Prop :=
  ∀ (j₀ : ℤ) (p : ℕ) (T : (w529820 ℂ j₀).toAffine.Point) (f : ℕ → ℂ → ℂ),
    j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p → addOrderOf T = p →
    (∀ k : ℕ, 0 < k → k < p → AnalyticAt ℂ (f k) 0 ∧
      (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ (w186983 (f k))) →
      ∃ (F : ℂ → ℂ) (S : (t : ℂ) → (w362772 j₀ t).toAffine.Point),
        AnalyticAt ℂ F 0 ∧
        HahnSeries.ofPowerSeries ℤ ℂ (w186983 F) = w213862 (w529820 ℂ j₀) p T ∧
        AnalyticAt ℂ (fun t : ℂ ↦ w420111 (w362772 j₀ t)) 0 ∧
        HahnSeries.ofPowerSeries ℤ ℂ (w186983 fun t : ℂ ↦ w420111 (w362772 j₀ t)) =
          w420111 (w529820 ℂ j₀) ∧
        (∀ᶠ t : ℂ in 𝓝[≠] 0, w420111 (w362772 j₀ t) ≠ (j₀ : ℂ)) ∧
        ∀ᶠ t in 𝓝 (0 : ℂ), addOrderOf (S t) = p ∧ F t = w213862 (w362772 j₀ t) p (S t) ∧
          ∀ k : ℕ, 0 < k → k < p → (k • S t).xRep 0 = f k t

def w371855 : Prop :=
  ∀ (j₀ : ℤ) (p : ℕ) (S : (t : ℂ) → (w362772 j₀ t).toAffine.Point) (f : ℕ → ℂ → ℂ) (a b : ℤ)
    (l : ℕ) (θ : ℂ), j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p → w036597 p j₀ a b l θ →
    (∀ k : ℕ, 0 < k → k < p → AnalyticAt ℂ (f k) 0) →
    (∀ᶠ t in 𝓝 (0 : ℂ), addOrderOf (S t) = p ∧
      ∀ k : ℕ, 0 < k → k < p → (k • S t).xRep 0 = f k t) →
    (l • S 0).xRep 0 = w551388 j₀ θ ((S 0).xRep 0) →
      ∃ (τ : ℂ → ℂ) (τ₀ : ℂ) (a b c d : ℤ), 0 < τ₀.im ∧
        (τ₀ = Complex.I ∨ τ₀ = Complex.exp (2 * Real.pi * Complex.I / 3)) ∧ ContinuousAt τ 0 ∧
        τ 0 = τ₀ ∧ a * d - b * c = p ∧ w645424 τ₀ = j₀ ∧ w295793 a b c d τ₀ = τ₀ ∧
        ∀ᶠ t in 𝓝 (0 : ℂ), w645424 (τ t) = w420111 (w362772 j₀ t) ∧
          w645424 (w295793 a b c d (τ t)) = w213862 (w362772 j₀ t) p (S t)

def w965423 : Prop :=
  ∀ (j₀ : ℤ) (τ₀ : ℂ) (a b c d : ℤ), j₀ = 0 ∨ j₀ = 1728 → 0 < τ₀.im →
    (τ₀ = Complex.I ∨ τ₀ = Complex.exp (2 * Real.pi * Complex.I / 3)) →
    w645424 τ₀ = j₀ → 0 < a * d - b * c → w295793 a b c d τ₀ = τ₀ →
      ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧
        (∀ᶠ τ in 𝓝 τ₀, w645424 (w295793 a b c d τ) = j₀ + ψ (w645424 τ - j₀)) ∧
        ∀ᶠ τ in 𝓝[≠] τ₀, w645424 τ ≠ j₀

def w141193 : Prop :=
  ∀ (j₀ : ℂ) (F G ψ : ℂ → ℂ) (φ : ℂ⟦X⟧), AnalyticAt ℂ F 0 → AnalyticAt ℂ G 0 →
    AnalyticAt ℂ ψ 0 → G 0 = j₀ → (∀ᶠ t in 𝓝[≠] (0 : ℂ), G t ≠ j₀) →
    (∀ᶠ t in 𝓝 (0 : ℂ), F t = j₀ + ψ (G t - j₀)) →
    (∀ μ : ℕ, ∃ g : ℂ⟦X⟧, w186983 F - C j₀ -
        Polynomial.aeval (w186983 G - C j₀) (trunc μ φ) = (w186983 G - C j₀) ^ μ * g) →
      φ = w186983 ψ

def w618659 : Prop :=
  w103207 → w613939 → w371855 → w965423 →
    w141193 → w314137 → w064157 →
      w921022

def w780344 : Prop :=
  ∀ (b₀ b₁ : ℤ) (p : ℕ) (τ₀ : ℂ) (L : ℂ → PeriodPair), 0 < τ₀.im → 0 < p →
    (∀ᶠ τ in 𝓝 τ₀, (L τ).ω₁ = τ ∧ (L τ).ω₂ = 1) →
    (b₀ * τ₀ + b₁) / p ∉ (L τ₀).lattice →
      ContinuousAt (fun τ ↦ (L τ).weierstrassP ((b₀ * τ + b₁) / p)) τ₀

def w805265 : Prop :=
  w113605 → w123001 → w472299 → w780344 →
    w371855

end w387988

