import P.M25832

set_option autoImplicit false
noncomputable section
namespace w299695.Y
open w810138 MvPolynomial
variable {g : ℕ} (Γ : Subgroup (w467740 g)) (K : IntermediateField ℚ ℂ) (M : ℕ) (ω ω' : ℝ) (V : Set (w300491 g))

def w361060 : Prop := ∃ 𝒬 : Finset (Set (w300491 g)), (𝒬.card : ℝ) ≤ ω ∧
  (∀ Q ∈ 𝒬, w733592 Γ Q ∧ Q ⊆ V ∧ w239815 K M (dim (w382262 Γ) Q) ω Q ∧ w571007 Γ ω' Q) ∧
    ∀ S, w733592 Γ S → S ⊆ V → ∃ Q ∈ 𝒬, S ⊆ Q

def w716924 : Prop := w989219 (w382262 Γ) V → ∀ S, IsLeast {S | w733592 Γ S ∧ V ⊆ S} S →
  ∃ (k : ℕ) (P : MvPolynomial (w529675 g M) ℂ), (k : ℝ) ≤ ω ^ 2 ∧ w042895 K k P ∧ (∃ τ ∈ V, eval (w814753 M τ) P ≠ 0) ∧
    ∀ T, w733592 Γ T → T ⊆ S → dim (w382262 Γ) V + dim (w382262 Γ) T < dim (w382262 Γ) S → ∀ τ ∈ V ∩ T, eval (w814753 M τ) P = 0

def w515360 : Prop := w989219 (w382262 Γ) V → dim (w382262 Γ) V = 1 → ∀ S, IsLeast {S | w733592 Γ S ∧ V ⊆ S} S →
  ∃ F : Finset (w300491 g), (F.card : ℝ) ≤ ω ∧ ↑F ⊆ V ∧ ∀ T, w733592 Γ T → T ⊆ S → dim (w382262 Γ) T + 2 ≤ dim (w382262 Γ) S →
    ∀ τ ∈ V ∩ T, (∃ τ₀ ∈ F, ∃ γ ∈ Γ, τ = v089970 γ.1 τ₀) ∧ w047238 K.toSubfield M (⌊ω⌋₊ ^ M ^ (2 * g)) τ ∧
      ∃ T₀, IsLeast {T₀ | w733592 Γ T₀ ∧ τ ∈ T₀} T₀ ∧ w571007 Γ ω' T₀

def w738162 (g M : ℕ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (w467740 g), (∀ γ : w467740 g, w217070 M γ.1 1 → γ ∈ Γ) → ∀ V, v556251 (w382262 Γ) V →
    ∀ δ D e K, 0 < e → v715206 D K → w350593 K M δ V → ∀ ω ω' : ℝ, ω = C δ e * (D : ℝ) ^ (1 / (e : ℝ)) → ω' = (C δ 1 * D : ℝ) ^ κ →
      w361060 Γ K M ω ω' V ∧ w716924 Γ K M ω V ∧ w515360 Γ K M ω ω' V

def v419420 : Prop := ∀ g, w143928 fun M => ∃ C κ, w738162 g M C κ
def w374723 : Prop := ∀ g M, 0 < M → w499190 g ∣ M → w738162 g M (w131897 g M) (w927159 M)

def v227629 : Prop := ∀ g M, 0 < M → w499190 g ∣ M → ∀ Γ : Subgroup (w467740 g), (∀ γ : w467740 g, w217070 M γ.1 1 → γ ∈ Γ) →
  ∀ d : ℕ, ∀ τ ∈ w499241 g, w047238 ⊥ M d τ →
    ∃ S, IsLeast {S | w733592 Γ S ∧ τ ∈ S} S ∧ w571007 Γ ((w927159 M * d : ℝ) ^ w927159 M) S

end w299695.Y
