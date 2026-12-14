import P.M80093
import P.M96860

set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix w063846
open w692049 (v080436 w962158)
open w306800 (w528174)

def w776868 : Prop := ∀ n₀ : ℕ, w632955 fun {D _ p _} e c => ∀ (M N : ℕ) γ θ (ι : Type) (s : Finset ι) (P : ι → w300491 e)
  (a : ι → w427199 D.n (w119390 p)), v080436 p M → (M * N * p) ^ c < s.card → θ ∈ w234091 D p → (∀ i ∈ s, w146112 (P i) γ ∧ v035323 (P i) ((P i).v475459 θ) ∧
    a i ∈ w234091 D p ∧ (∀ k, w541669 n₀ ((a i)⁻¹ * γ ^ k * a i)) ∧ w541669 N ((a i)⁻¹ * θ * a i)) → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ κ ∈ w784683 D p M,
      let η := a i * κ * (a j)⁻¹
      η ∈ e.w611110 ∧ η * γ = γ * η ∧ η * θ = θ * η ∧ v035323 ((P i).v475459 η) (P j)
def w299519 : Prop := ∀ D : w063846, ∃ (N₀ : ℕ) (𝒮 : Finset (w427199 D.n ℚ)), (∀ P ∈ 𝒮, w962158 N₀ P) ∧ ∀ (p N : ℕ) (a : w427199 D.n (w119390 p)), p.Prime →
  Lie.v298013 D.L a → w541669 N a → ∃ P ∈ 𝒮, ∃ d α, w933418.w940399 D D d α ∧ w541669 1 (a⁻¹ * w342685 p (α * P))
def w216203 : Prop := ∀ (D : w063846) 𝔱 x s, w871026 D 𝔱 x → w036862 D 𝔱 s → ∃ t ∈ 𝔱, s ∈ Algebra.adjoin ℚ {ad D.L ℚ t}

end w581521.w380013
