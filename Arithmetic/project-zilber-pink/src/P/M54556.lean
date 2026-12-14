import P.M42580

set_option autoImplicit false
noncomputable section
namespace w056784
open w810138 w228282 MvPolynomial

def w255455 : Prop := ∀ g r M, 0 < M → w499190 g ∣ M → ∀ Γ : Subgroup (w467740 (g + r)), (∀ γ ∈ Γ, w419489 γ) →
  (∀ γ : w467740 (g + r), w419489 γ → (∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) → ∀ V, v556251 (w982834 g r) (w575016 Γ) V →
    ∀ (δ : ℕ) (𝒢 : Set (MvPolynomial (w247873 g r M) ℂ)), (∀ P ∈ 𝒢, ∃ k ≤ δ, P.IsHomogeneous k) →
      V = {T ∈ w982834 g r | ∀ P ∈ 𝒢, eval (w596062 M T) P = 0} →
      {W | w061664 (w982834 g r) (w575016 Γ) (w699632 Γ) V W}.Finite ∧
      {W | w061664 (w982834 g r) (w575016 Γ) (w699632 Γ) V W}.ncard ≤ ack 8 (δ + M + r) ∧
      ∀ W, w061664 (w982834 g r) (w575016 Γ) (w699632 Γ) V W →
        w943908 M (dim (w982834 g r) (w575016 Γ) W) (ack 8 (δ + M + r)) W
def w727788 : Prop := ∀ g n M, 0 < M → w499190 g ∣ M → ∀ Γ : Subgroup (w467740 g),
  (∀ γ : w467740 g, (∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) → ∀ V, v556251 (v003294 g n) (w702185 Γ n) V →
    ∀ (δ : ℕ) (𝒢 : Set (MvPolynomial (w247873 g (n + 1) M) ℂ)), (∀ P ∈ 𝒢, ∃ k ≤ δ, P.IsHomogeneous k) →
      (∀ p ∈ v003294 g n, ∀ t, p ∈ V ↔ ∀ P ∈ 𝒢, eval (co M (w242912 p t)) P = 0) →
      {W | w061664 (v003294 g n) (w702185 Γ n) (w010729 Γ) V W}.Finite ∧
      {W | w061664 (v003294 g n) (w702185 Γ n) (w010729 Γ) V W}.ncard ≤ ack 8 (δ + M + 2 * n + 2) ∧
      ∀ W, w061664 (v003294 g n) (w702185 Γ n) (w010729 Γ) V W →
        w142894 M (dim (v003294 g n) (w702185 Γ n) W) (ack 8 (δ + M + 2 * n + 2)) W
end w056784
