import P.M32708

set_option autoImplicit false
noncomputable section
namespace w175273
open Matrix w581521 w892357
section
variable {n : ℕ} (D : w194980 n) (μ₀ a : w295602 n ℂ) (G : Submodule ℚ (Fin n ⊕ Fin n → ℚ))
def w253276 : Prop := (∀ x ∈ G, ∀ y ∈ G, Sum.elim (ad D.L ℚ (x ∘ .inl) *ᵥ y ∘ .inl) (ad D.L ℚ (x ∘ .inr) *ᵥ y ∘ .inr) ∈ G) ∧
  ∀ s ∈ D.u, Sum.elim s (fun _ => 0) ∈ G ∧ Sum.elim (fun _ => 0) s ∈ G
def v892529 : Set (w295602 n ℂ) := {μ ∈ v202846 D μ₀ | Sum.elim a μ ∈ w228282.w534672 ℂ (G : Set (Fin n ⊕ Fin n → ℚ))}
end
def v795985 {g r : ℕ} (𝔲 : w228282.Sub r) (𝔥 : w810138.Lie ((g + g) + (r + r))) : Prop := ∀ T T', w228282.w668408 𝔥 (w228282.w228578 T T') →
  ∀ Z ∈ w228282.v460018 (w228282.v482476 g 𝔲) T, ∀ Z' ∈ w228282.v460018 (w228282.v482476 g 𝔲) T', w228282.w668408 𝔥 (w228282.w228578 Z Z')
def w126327 : Prop := w558999 fun _ r B => ∀ 𝔲 (E₂ : w063846) e₂ 𝔥 (G : w508236 E₂.n) γ, ∀ δ ∈ B.D.w499190 3, w234091.w028215 (E := E₂) e₂ → w228282.w419489 γ → v795985 𝔲 𝔥 →
  ∃ w643958 G', v795985 𝔲 w643958 ∧ ∀ a, ∀ z ∈ B.X r, v033979 B B e₂ 𝔥 G a z ↔ v033979 B B e₂ w643958 G' a (v481252 γ δ z)
def w008634 : Prop := w625077 fun _ D μ₀ _ _ B 𝔲 e => ∀ a ∈ v202846 D μ₀, ∀ (E₂ : w063846) e₂, w234091.w028215 (E := E₂) e₂ →
  (∀ G, w253276 D G → (v892529 D μ₀ a G).Nonempty → ∃ 𝔥 G₂, v795985 𝔲 𝔥 ∧ {z | v033979 B B e₂ 𝔥 G₂ (e.σ a) z} = e.σ '' v892529 D μ₀ a G) ∧
  ∀ 𝔥 G₂, v795985 𝔲 𝔥 → ∀ μ ∈ v202846 D μ₀, v033979 B B e₂ 𝔥 G₂ (e.σ a) (e.σ μ) →
    ∃ G, w253276 D G ∧ v892529 D μ₀ a G = {μ' ∈ v202846 D μ₀ | v033979 B B e₂ 𝔥 G₂ (e.σ a) (e.σ μ')}
def w786934 : Prop := w432984 → w436873 → w176406 → w420961 → w390190 → w781405 → w594480 → w993993 → w549248 → w772392 → w126327 → w008634 → w448333 → w006054 → w282578 → w809032 →
  (∃ S, w093544 S) → w555635
end w175273
