module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Normed.Ring.Ultra

@[expose] public section

noncomputable section
namespace w439130.w843312.w448691

def w024890 : Prop := ∀ (W A I : Type) [Fintype W] [Fintype A] [Fintype I] (wt : W → ℝ) (L : A → I → W → ℝ)
  (μ : I → W → ℝ) (c R : A → W → ℝ) (m : A → ℝ), (∀ w, 0 ≤ wt w) → (∀ a, 0 < m a) →
    (∀ a, ∑ w, wt w * c a w = 0) → (∀ a i, ∑ w, wt w * L a i w = 0) →
    (∀ a i w, c a w + m a * (L a i w - μ i w) ≤ R a w) → ∀ a a₀ i o,
      ∑ w, wt w * max 0 (L a i w - L a o w - L a₀ i w + L a₀ o w) ≤
        (∑ w, wt w * R a w) / m a + (∑ w, wt w * R a₀ w) / m a₀ + ∑ w, wt w * μ i w + ∑ w, wt w * μ o w

def w989307 : Prop := ∀ (W : Type) [Fintype W] (wt Ω Ω' e Δ Δ' : W → ℝ) (A : ℝ), (∀ w, 0 ≤ wt w) →
  ∑ w, wt w * Ω w = 0 → ∑ w, wt w * Ω' w = 0 → (∀ w, Ω w + e w ≤ Δ w) → (∀ w, Ω' w + e w ≤ Δ' w) →
    (∀ w, 0 ≤ Δ w) → (∀ w, 0 ≤ Δ' w) → -A ≤ ∑ w, wt w * e w →
      ∑ w, wt w * max 0 (Ω w - Ω' w) ≤ ∑ w, wt w * Δ w + ∑ w, wt w * Δ' w + A

def w617917 : Prop := ∀ (W : Type) [Fintype W] (wt h μ ν r : W → ℝ) (n η : ℝ), 0 < n → (∀ w, 0 ≤ wt w) →
  ∑ w, wt w * h w = 0 → (∀ w, h w ≤ n * μ w + η * n * ν w + r w) →
    -(η * ∑ w, wt w * ν w) - (∑ w, wt w * r w) / n ≤ ∑ w, wt w * μ w

def w538585 : Prop := ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ), IsNonarchimedean w →
  ∀ (A : Type) [Fintype A] (s s' α β : A → F) (μ κ κ' : ℝ), 0 ≤ μ → 0 ≤ κ → 0 ≤ κ' →
    (∀ a b, w (s a * s' b - s' a * s b) ≤ μ) → (∀ a, w (α a) ≤ κ) → (∀ b, w (β b) ≤ κ') →
      w ((∑ a, α a * s a) * (∑ b, β b * s' b) - (∑ b, β b * s b) * (∑ a, α a * s' a)) ≤ κ * κ' * μ

end w439130.w843312.w448691
