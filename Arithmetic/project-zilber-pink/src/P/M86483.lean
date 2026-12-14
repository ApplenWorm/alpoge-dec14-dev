import P.M47845

set_option autoImplicit false
noncomputable section
namespace w581521.w964983.v715206
open Filter Topology

def w269569 : Prop := ∀ (D : w063846) (M : ℕ), 0 < M → 3 ∣ M → ∀ y₁ ∈ D.X, ∃ (g : w427199 D.n ℂ), ∃ O ∈ 𝓝[D.X] y₁,
  ‖D.w825404 g y₁‖ = v376252 D y₁ ∧ ∀ f ∈ D.w414667, ∃ E : ℕ → w295602 D.n ℝ → ℂ, (∀ᶠ k in atTop, D.w387038 M k (E k) ∧ w488775 D k (E k)) ∧
    TendstoUniformlyOn (fun k y => E k y * D.w825404 g y ^ k) f atTop O ∧ ∀ y ∈ D.X, (∀ γ ∈ D.w499190 M, v089970 γ y ≠ y₁) →
      Tendsto (fun k => ‖E k y‖ ^ 2 * (v376252 D y * v376252 D y₁) ^ k) atTop (𝓝 0)
def w546966 : Prop := ∀ (D : w063846) (M : ℕ), 0 < M → 3 ∣ M → ∃ 𝒞 : Set D.w498032, 𝒞.Finite ∧
  (∀ y ∈ D.X, ∃ γ ∈ D.w499190 M, ∃ a ∈ 𝒞, v089970 γ y ∈ a.set) ∧ ∀ a ∈ 𝒞, ∃ k f, 0 < k ∧ D.w387038 M k f ∧ w135607 a k f


end w581521.w964983.v715206
