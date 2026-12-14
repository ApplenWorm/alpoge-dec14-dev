import P.M25832

set_option autoImplicit false
noncomputable section
namespace w299695.X
open w810138

def w166273 : Prop := ∀ g M, 0 < M → w499190 g ∣ M → ∀ Γ : Subgroup (w467740 g), (∀ γ : w467740 g, w217070 M γ.1 1 → γ ∈ Γ) →
  ∀ V, v556251 (w382262 Γ) V → ∀ δ D K, v715206 D K → w350593 K M δ V → ∀ W, w061664 (w382262 Γ) Γ V W →
    w350593 Set.univ M (w731930 12 (w131897 g M δ 1 * D + M ^ (2 * g) + M + 65536)) W

end w299695.X
