import P.M25832

set_option autoImplicit false
namespace w299695
open w810138

def w931419 (g M : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ Γ : Subgroup (w467740 g), (∀ γ : w467740 g, w217070 M γ.1 1 → γ ∈ Γ) → ∀ V, v556251 (w382262 Γ) V → ∀ δ, w350593 Set.univ M δ V →
    {W | w061664 (w382262 Γ) Γ V W}.Finite ∧ {W | w061664 (w382262 Γ) Γ V W}.ncard ≤ C δ ∧
      ∀ W, w061664 (w382262 Γ) Γ V W → w239815 Set.univ M (dim (w382262 Γ) W) (C δ) W

def w237394 : Prop := ∀ g M, 0 < M → w499190 g ∣ M → w931419 g M fun δ => ack 8 (δ + M)

end w299695
