import P.M92253
import P.M49056

set_option autoImplicit false
noncomputable section
namespace w581521.w030224
open Matrix w581521.w397618 w581521.w397618.w534253 w581521.v169275 w581521.w243304

structure w997872 {G ι : Type} [Group G] (Γ Δ 𝒦 : Subgroup G) (𝒥 : ℕ → Subgroup G) (δ : ι → G) : Prop where
  inf : Δ ⊓ 𝒦 = Γ
  mem : ∀ i, δ i ∈ 𝒦
  w831843 : Antitone 𝒥 ∧ ∀ j, 𝒥 j ≤ 𝒦 ∧ ∀ k ∈ 𝒦, ∀ a ∈ 𝒥 j, k * a * k⁻¹ ∈ 𝒥 j
  w059429 : ∀ i, ∀ η ∈ Δ, (∀ j, ∃ a ∈ Γ ⊓ 𝒥 j, δ i * (a * η) * (δ i)⁻¹ ∈ Δ) ∧ ∃ γ ∈ Γ, (δ i)⁻¹ * (γ * η) * δ i ∈ Δ
  w519805 : ∀ η ∈ Δ, ∀ j, ∃ j', ∀ a ∈ 𝒥 j', η * a * η⁻¹ ∈ 𝒥 j
  fin : ∀ j, ∃ N, 0 < N ∧ ∀ i, δ i ^ N ∈ 𝒥 j
  int : ∀ η ∈ Δ, ∀ η' ∈ Δ, ∀ N, 0 < N → ∃ j, ∀ γ ∈ Γ, ∀ s, s = η' * γ * η → (∀ i, δ i ^ N * s * (δ i ^ N)⁻¹ * s⁻¹ ∈ 𝒥 j) →
    ∀ i (l : ℕ), η * ((δ i ^ l)⁻¹ * s) * η⁻¹ ∈ 𝒦 → s ∈ 𝒦
  w641148 : ∀ i N, 0 < N → ∃ η ∈ Δ, η * δ i ^ N * η⁻¹ ∉ 𝒦
def w724498 : Prop := w914087 fun T m _ V p _ _ _ _ r _ => ∀ x s δ Φ φ Δ, w889322 p r x s δ Φ φ → m.v542217 w340002 x → w646443 m V Δ → m.Γ ≤ Δ →
  (∀ i, ∀ η ∈ Δ, (∃ γ ∈ m.Γ, δ i * (γ * η) * (δ i)⁻¹ ∈ Δ) ∧ ∃ γ ∈ m.Γ, (δ i)⁻¹ * (γ * η) * δ i ∈ Δ) → w962158 m V Δ x ∨ ∃ i N, 0 < N ∧
    ∀ η a : ℕ → T.G, (∀ k, η k ∈ Δ ∧ a k ∈ m.Γ ∧ η (k + 1) = δ i * (a k * η k) * (δ i)⁻¹) → m.w217210 V m.Γ (η N • x) (η 0 • x)
def w260169 : Prop := w914087 fun _ m _ V p _ _ _ _ r _ => m.w388782 V → ∀ s g Φ φ A y y', w727035 p s g Φ r r φ → w899098 m m g⁻¹ ≤ p + 1 → v080436 m A → m.w862183 V A →
  (∀ a ∈ A, g * a * g⁻¹ ∈ m.Γ → g * a * g⁻¹ ∈ A) → m.v542217 w340002 y → m.v542217 w340002 y' → m.w217210 V A y y' → m.w300491 V (s • g • y) →
    m.w300491 V (s • g • y') → m.w217210 V A (s • g • y) (s • g • y')
def w277387 : Prop := w914087 fun _ m _ V p _ _ _ _ r _ => m.w388782 V → ∀ x s δ Φ φ Δ 𝒦 𝒥, w889322 p r x s δ Φ φ → m.v542217 w340002 x → w646443 m V Δ →
  w997872 m.Γ Δ 𝒦 𝒥 δ → (∀ i, w899098 m m (δ i)⁻¹ ≤ p + 1) → (∀ j, v080436 m (m.Γ ⊓ 𝒥 j) ∧ m.w862183 V (m.Γ ⊓ 𝒥 j)) → w962158 m V Δ x
def v508713 : Prop := w139441 fun _ 𝔱 ρ M T o m => v783488 fun r _ => w119390 fun p v => ∀ (δ : Fin T.n → T.G) Δ, w265480 o (w851664 _ r M) Δ →
  (∀ j, w933418.v261831 v 𝔱 M (ρ.e (ρ.J (j.cast o.can.2), 1)) (o.mat (δ j)) ∧ ∀ N ∈ T.Op, (N.subgroupOf m.Γ).Normal →
    (∀ γ ∈ N, γ ∈ m.Γ → (δ j)⁻¹ * γ * δ j ∈ m.Γ) → p ∣ N.relIndex m.Γ) →
  ∃ Δ' ≤ Δ, ∃ 𝒦 𝒥, w997872 m.Γ Δ' 𝒦 𝒥 δ ∧ ∀ j, v080436 m (m.Γ ⊓ 𝒥 j) ∧ ¬ p ∣ (m.Γ ⊓ 𝒥 j).relIndex m.Γ

end w581521.w030224
