import P.M45749
import P.M95527
section

noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140 w439130.v447140.v804606
open _root_.NumberField w439130

def w087953 (d : ℕ) : ℕ := 16 * (d + 1) ^ 2

def w730594 (F : Type) [Field F] [NumberField F] (d : ℕ) : ℝ :=
  (w087953 d : ℝ) * (1 + Real.log |(discr F : ℝ)|)

def w267720 {R : Type} [CommRing R] {N : ℕ} (y : Fin (N - 1) → Fin N → R) (j : Fin N) : R :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (w539149 j i))

def w418536 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ x : InfinitePlace F → ℝ, (∀ w, 0 ≤ x w) → ∃ θ : 𝓞 F, ∀ w : InfinitePlace F, |w (θ :
      F) - x w| ≤ Real.exp (w730594 F d)

def w510443 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ x : F, ∃ β : 𝓞 F, ∀ w : InfinitePlace F, w (x - (β : F)) ≤ Real.exp (w730594 F d)

def w215272 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ U : Ideal (𝓞 F), U ≠ ⊥ → ∃ u ∈ U, u ≠ 0 ∧
    ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (w730594 F d) * (Ideal.absNorm U : ℝ) ^ ((1 : ℝ) / d)

def w510321 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : ι → 𝓞 F) (x : ℤ), (∀ g, V g ≠ 0) → x ≠ 0 →
    (∀ v : FinitePlace F, ∃ g, v ((x : 𝓞 F) : F) ≤ v ((∏ g' ∈ Finset.univ.erase g, V g' : 𝓞 F) :
        F)) →
    ∃ A : ι → 𝓞 F, ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, V g' = (x : 𝓞 F) ∧
      ∀ g, v896959.w168457 (A g) ≤ ((d : ℝ) + 2) * ∑ g', v896959.w168457 (V g') + w439130.v023688 x + ((Fintype.card ι : ℝ) +
          1) * w730594 F d

def w770676 : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F], 2 ≤ N → ∀ y : Fin (N - 1) → Fin N → F, LinearIndependent F y →
  ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ y b = 0) → ∃ μ : F, μ ≠ 0 ∧ ∀ j, w267720 y j = μ * ξ j

def w479089 : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [NumberField F], 2 ≤ N → ∀ ξ : Fin N → F, ξ ≠ 0 →
    ∃ j₁ j₂ : Fin N, j₁ ≠ j₂ ∧ ξ j₁ ≠ 0 ∧ v818239 ξ ≤ ((N : ℝ) - 1) * v818239 (![ξ j₁, ξ j₂] : Fin 2 → F)

def w950520 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ ξ₁ ξ₂ : 𝓞 F, ξ₁ ≠ 0 →
    ∃ (a cc g s₀ t₀ : 𝓞 F) (M₀ : ℤ) (w403562 : ℕ), w403562 ≤ d ∧ M₀ ≠ 0 ∧ w439130.v023688 M₀ ≤ w730594 F d ∧
      (M₀ : 𝓞 F) * ξ₁ = g * a ∧ (M₀ : 𝓞 F) * (ξ₂ + (w403562 : 𝓞 F) * ξ₁) = g * cc ∧
      s₀ * a + t₀ * cc = (M₀ : 𝓞 F) ∧ cc ≠ 0 ∧
      (∀ x ∈ [a, cc, s₀, t₀], v896959.w168457 x ≤ v818239 (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) + w730594 F d) ∧
      v896959.w168457 g ≤ max (v896959.w168457 ξ₁) (v896959.w168457 ξ₂) + w730594 F d ∧
      (d : ℝ) * v818239 (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) - w730594 F d ≤ Real.log |(Algebra.norm ℤ cc
          : ℝ)|

def w254997 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ x : 𝓞 F,
    w439130.v023688 (Algebra.norm ℤ x) ≤ (d : ℝ) * v896959.w168457 x ∧
    (x ≠ 0 → ∀ w : InfinitePlace F, -(((d : ℝ) - 1) * v896959.w168457 x) ≤ Real.log (w (x : F)))

end w403962.w560503
