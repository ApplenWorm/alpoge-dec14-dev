module
public import P.M22951

@[expose] public section

namespace w387988

open PowerSeries Complex Filter Topology

noncomputable def w645424 (z : ℂ) : ℂ :=
  1728 * ModularForm.E₄ (UpperHalfPlane.ofComplex z) ^ 3 /
    (ModularForm.E₄ (UpperHalfPlane.ofComplex z) ^ 3 - ModularForm.E₆ (UpperHalfPlane.ofComplex z) ^ 2)

noncomputable def w295793 (a b c d : ℤ) (τ : ℂ) : ℂ := (a * τ + b) / (c * τ + d)

noncomputable def w186983 (f : ℂ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n ↦ iteratedDeriv n f 0 / n.factorial

noncomputable def w657784 (j₀ : ℂ) (ψ : ℂ → ℂ) (s : ℂ) : ℂ :=
  (2 * deriv ψ s * deriv (deriv (deriv ψ)) s - 3 * deriv (deriv ψ) s ^ 2) *
      ((j₀ + s) ^ 2 * (j₀ + s - 1728) ^ 2 * ((j₀ + ψ s) ^ 2 * (j₀ + ψ s - 1728) ^ 2)) +
    deriv ψ s ^ 4 * ((j₀ + ψ s) ^ 2 - 1968 * (j₀ + ψ s) + 2654208) *
      ((j₀ + s) ^ 2 * (j₀ + s - 1728) ^ 2) -
    deriv ψ s ^ 2 * ((j₀ + s) ^ 2 - 1968 * (j₀ + s) + 2654208) *
      ((j₀ + ψ s) ^ 2 * (j₀ + ψ s - 1728) ^ 2)

def w925602 : Prop :=
  ∀ (j₀ : ℤ), j₀ = 0 ∨ j₀ = 1728 → ∀ (u : ℂ) (φ ψ : ℂ⟦X⟧), u ≠ 0 → w650034 (j₀ : ℂ) u φ →
    w650034 (j₀ : ℂ) u ψ → φ = ψ

def w064157 : Prop :=
  ∀ (j₀ u : ℂ) (ψ : ℂ → ℂ), AnalyticAt ℂ ψ 0 → ψ 0 = 0 → deriv ψ 0 = u →
    (∀ᶠ s in 𝓝 0, w657784 j₀ ψ s = 0) → w650034 j₀ u (w186983 ψ)

def w586328 : Prop :=
  ∀ (j₀ : ℂ) (ψ : ℂ → ℂ) (A : MvPolynomial (Fin 2) ℂ), AnalyticAt ℂ ψ 0 →
    MvPolynomial.aeval ![C j₀ + X, C j₀ + w186983 ψ] A = 0 →
      ∀ᶠ s in 𝓝 0, MvPolynomial.eval ![j₀ + s, j₀ + ψ s] A = 0

def w750352 : Prop :=
  ∀ (p : ℕ) (a b c d : ℤ) (A : MvPolynomial (Fin 2) ℂ) (τ₀ : ℂ), p.Prime → a * d - b * c = p →
    A.degreeOf 1 ≤ p → 0 < τ₀.im → (∀ᶠ τ in 𝓝 τ₀,
      MvPolynomial.eval ![w645424 τ, w645424 (w295793 a b c d τ)] A = 0) → A = 0

def w512824 : Prop :=
  ∀ (g R M : ℂ → ℂ) (τ₀ ζ : ℂ) (e : ℕ), 0 < e → IsPrimitiveRoot ζ e → AnalyticAt ℂ g τ₀ →
    g τ₀ = 0 → deriv g τ₀ ≠ 0 → AnalyticAt ℂ R τ₀ → R τ₀ = τ₀ → AnalyticAt ℂ M τ₀ → M τ₀ = τ₀ →
    (∀ᶠ τ in 𝓝 τ₀, g (R τ) = ζ * g τ) → (∀ᶠ τ in 𝓝 τ₀, R (M τ) = M (R τ)) →
      ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧ deriv ψ 0 = deriv M τ₀ ^ e ∧
        ∀ᶠ τ in 𝓝 τ₀, g (M τ) ^ e = ψ (g τ ^ e)

def w116400 : Prop :=
  ∀ (p : ℕ) (j₀ : ℤ) (u : ℂ), p.Prime → w057407 p j₀ u →
    ∃ (g R : ℂ → ℂ) (τ₀ ζ : ℂ) (e : ℕ) (a b c d : ℤ), 0 < e ∧ IsPrimitiveRoot ζ e ∧
      0 < τ₀.im ∧ a * d - b * c = p ∧ AnalyticAt ℂ g τ₀ ∧ g τ₀ = 0 ∧ deriv g τ₀ ≠ 0 ∧
      AnalyticAt ℂ R τ₀ ∧ R τ₀ = τ₀ ∧ w295793 a b c d τ₀ = τ₀ ∧
      deriv (w295793 a b c d) τ₀ ^ e = u ∧ (∀ᶠ τ in 𝓝 τ₀, g (R τ) = ζ * g τ) ∧
      (∀ᶠ τ in 𝓝 τ₀, R (w295793 a b c d τ) = w295793 a b c d (R τ)) ∧
      ∀ᶠ τ in 𝓝 τ₀, w645424 τ = j₀ + g τ ^ e

def w314137 : Prop :=
  ∀ (j₀ : ℂ) (ψ : ℂ → ℂ) (τ₀ : ℂ) (a b c d : ℤ), 0 < τ₀.im → 0 < a * d - b * c →
    w645424 τ₀ = j₀ → AnalyticAt ℂ ψ 0 →
    (∀ᶠ τ in 𝓝 τ₀, w645424 (w295793 a b c d τ) = j₀ + ψ (w645424 τ - j₀)) →
    (∀ᶠ τ in 𝓝[≠] τ₀, w645424 τ ≠ j₀) → ∀ᶠ s in 𝓝 0, w657784 j₀ ψ s = 0

def w195398 : Prop :=
  w925602 → w064157 → w586328 → w750352 → w512824 →
    w116400 → w314137 → w616529

end w387988
