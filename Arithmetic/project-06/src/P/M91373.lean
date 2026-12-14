module
public import P.M01398

@[expose] public section

namespace w387988

open NumberField Module IsDedekindDomain

def w959603 {F : Type} [Field F] (W₁ W₂ : WeierstrassCurve F) (σ : F →+* ℂ) (α : ℂ) : Prop :=
  ∃ L₁ L₂ : PeriodPair, w266749 (W₁.map σ) L₁ ∧ w266749 (W₂.map σ) L₂ ∧
    ∀ ω ∈ L₁.lattice, α * ω ∈ L₂.lattice

def w915638 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (σ : F →+* ℂ) (α : ℂ),
    W₁.Δ ≠ 0 → W₂.Δ ≠ 0 → w959603 W₁ W₂ σ α → IsAlgebraic ℚ α

def w964947 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (σ : F →+* ℂ) (α : ℂ)
    (τ : ℂ ≃+* ℂ), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 → w959603 W₁ W₂ σ α →
      w959603 W₁ W₂ ((τ : ℂ →+* ℂ).comp σ) (τ α)

def w526576 {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e, w900482 W p e ∧ ∀ σ, ∃ c : ZMod p, ∀ v, w465311 W σ (e v) = e (c • v)

def w512307 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (v : HeightOneSpectrum (𝓞 F)), W.Δ ≠ 0 → p.Prime → (p : 𝓞 F) ∈ v.asIdeal →
      v.valuation F (w420111 W) ≤ 1 → w526576 W p →
      p ≤ 144 * finrank ℚ F + 1

def w739601 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (p : ℕ), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 →
    p.Prime → 144 * 480 * finrank ℚ F + 1 < p → w999710 W₁ W₂ p → ¬ w169197 W₁ W₂ →
      (w182528 W₁ → w763110 W₁ p) → w300788 W₁ W₂

def w228146 : Prop :=
  w778656 → w513139 → w512307 → w739601

end w387988
