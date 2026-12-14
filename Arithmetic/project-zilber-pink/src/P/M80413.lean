import P.M68479

set_option autoImplicit false
noncomputable section
namespace w581521.H
open Matrix Complex w581521.w063846

def v897839 {D : w063846} (c : D.w498032) : Prop := ∃ π : Fin 5 → w427199 D.n ℚ, (∀ j, π 4 *ᵥ w684624 (c.N j) = w684624 (c.N j)) ∧ ∑ a, π a = 1 ∧
  (∀ a b, π a * π b = if a = b then π a else 0) ∧ ∀ s : ℚ, 0 < s → D.v463352 D (∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a)
def w571805 : Prop := ∀ D : w063846, ∃ 𝒞 : Set D.w498032, 𝒞.Finite ∧ (∀ c ∈ 𝒞, v897839 c) ∧
  ∀ y ∈ D.X, ∃ γ ∈ D.w499190 3, ∃ c ∈ 𝒞, v089970 γ y ∈ c.set
def w790329 : Prop := ∀ (D : w063846) (κ : Type) [Fintype κ] (θ : w295602 D.n ℝ → κ → ℂ) 𝒯, D.Base 3 θ 𝒯 → ∀ c : D.w498032, ∃ C : ℝ, 0 < C ∧
  ∀ y ∈ c.set, Real.exp (-(C * (1 + ‖y‖))) ≤ w987572 D θ 𝒯 y ∧ w987572 D θ 𝒯 y ≤ C * Real.exp (-(‖y‖ / C))
def w587372 : Prop := w571805 → w790329 → w355539
def w876214 : Prop := ∀ (D : w063846) (C : D.v410370) (k : ℕ), (∀ i, D.w387038 3 k fun y => C.θ 3 y i) → ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧
  ∀ σ x x' x'' u u'' α β, σ ζ = ζ → D.v463352 D α → D.v463352 D β → C.w180751 σ x x' u → C.w180751 σ (v481252 D α x) x'' u'' → w502244 u u'' α β →
    ∀ i j, σ (C.θ 3 (v481252 D α x) i / (D.w825404 (α.map Rat.cast) x ^ k * C.θ 3 x j)) =
      C.θ 3 (v481252 D β x') i / (D.w825404 (β.map Rat.cast) x' ^ k * C.θ 3 x' j)
end w581521.H
