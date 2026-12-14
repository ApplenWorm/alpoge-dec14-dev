import P.M25832

set_option autoImplicit false
noncomputable section
namespace w299695.X
open w810138
variable {g : ℕ}

def w276903 (Γ : Subgroup (w467740 g)) (K : Set ℂ) (M : ℕ) (ω ω' : ℝ) (S V : Set (w300491 g)) : Prop :=
  ∃ 𝒬 : Set (Set (w300491 g)), 𝒬.Finite ∧ (𝒬.ncard : ℝ) ≤ ω ∧
    (∀ Q ∈ 𝒬, w018698 (w382262 Γ) Γ S V Q ∧ w239815 K M (dim (w382262 Γ) Q) ω Q ∧
      ∃ T, IsLeast {T | w733592 Γ T ∧ Q ⊆ T} T ∧ w571007 Γ ω' T) ∧
    ∀ W, w018698 (w382262 Γ) Γ S V W → ∃ Q ∈ 𝒬, W ⊆ Q

def w515881 (g M : ℕ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (w467740 g), (∀ γ : w467740 g, w217070 M γ.1 1 → γ ∈ Γ) → ∀ S V, w733592 Γ S → v556251 (w382262 Γ) V → V ⊆ S →
    ∀ δ D e K, 0 < e → v715206 D K → w350593 K M δ V →
      w276903 Γ K M (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) S V

def w178235 : Prop := ∀ g M, 0 < M → w499190 g ∣ M → w515881 g M (w131897 g M) (w927159 M)

end w299695.X
