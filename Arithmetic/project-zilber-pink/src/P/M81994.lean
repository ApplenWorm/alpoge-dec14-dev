import P.M38515
import P.M96277

set_option autoImplicit false
noncomputable section
namespace w175273.v074069
open Matrix Complex w581521
open w810138 (v460876 w300491 w467740 v886128 w805591 w073643)
open w228282 (w982834 w833695 v918804 low)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def w930257 : Prop := w228282.w820043 fun g r M 𝔲 𝒟 => ∃ (n : ℕ) (D : w194980 n) (μ₀ : w295602 n ℂ) (Γ : Subgroup (w473129 n)) (ε : w300491 (g + r) → w295602 n ℂ),
  μ₀ ∈ w715738 D ∧ v724242 D μ₀ Γ ∧ Set.BijOn ε (w982834 g r) (v202846 D μ₀) ∧ w293545 D μ₀ = (g + r) * (g + r + 1) / 2 ∧
  (∀ T ∈ w982834 g r, ∀ T' ∈ w982834 g r, Eqv D Γ (ε T) (ε T') ↔ T' ∈ w810138.w059429 (w228282.w457624 g r M) (w228282.v460018 (w228282.v482476 g 𝔲) T)) ∧
  (∀ W ⊆ w982834 g r, w228282.v556251 (w982834 g r) 𝒟.w357546 W ↔ w228282.v556251 (v202846 D μ₀) (w382262 D μ₀ Γ) (ε '' W)) ∧
  (∀ S, 𝒟.w060384 S → S ⊆ w982834 g r ∧ w733592 D μ₀ Γ (ε '' S)) ∧ ∀ S', w733592 D μ₀ Γ S' → ∃ S, 𝒟.w060384 S ∧ ε '' S = S'

section
variable {n g r : ℕ} (𝔲 : w228282.Sub r) (D : w194980 n) (ρ : w295602 n ℚ →ₗ[ℚ] v460876 (g + r) ℚ)
structure w497977 : Prop where
  inj : Function.Injective ρ
  w370625 : ∀ A, w228282.w155687 A ↔ ∃ x, ρ x = A
  int : ∀ x, (∃ b, x = w684624 b) ↔ ∃ B, ρ x = v886128 B
  w059037 : ∀ x y, ρ (ad D.L ℚ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x
  w : ρ D.w = -w228282.v599993 g r
  u : (∀ S ∈ 𝔲, S.IsSymm) ∧ ∀ x, x ∈ D.u ↔ ρ x ∈ w228282.v482476 g 𝔲
def v857391 (K : Type) [Field K] : w295602 n K →ₗ[K] v460876 (g + r) K :=
  Fintype.linearCombination K fun i => (ρ (Pi.single i 1)).map Rat.cast
def w588642 (T : w300491 (g + r)) (μ : w295602 n ℂ) : Prop := T ∈ w982834 g r ∧ w228282.w779923 T = (2 * I) • v857391 ρ ℂ μ
def w691908 (K : Type) [Field K] (p : v460876 (g + r) K) (a : w427199 n K) : Prop := p ∈ symplecticGroup (Fin (g + r)) K ∧
  (∀ j, p *ᵥ low K g j = low K g j) ∧ ∀ x, v857391 ρ K (a *ᵥ x) * p = p * v857391 ρ K x
def w671985 (Λ : Subgroup (w467740 (g + r))) (Γ : Subgroup (w473129 n)) : Prop :=
  (∀ γ ∈ Γ, ∃ β ∈ Λ, w691908 ρ ℚ (v886128 β.1) (γ.1.map Int.cast)) ∧ ∀ β ∈ Λ, ∃ γ ∈ Γ, w691908 ρ ℚ (v886128 β.1) (γ.1.map Int.cast)
end
def w335149 (Q : ∀ {n g r : ℕ}, w228282.Sub r → w194980 n → (w295602 n ℚ →ₗ[ℚ] v460876 (g + r) ℚ) → w300491 (g + r) → w295602 n ℂ → Prop) : Prop :=
  ∀ n g r 𝔲 D ρ T₀ μ₀, w497977 𝔲 D ρ → w588642 ρ T₀ μ₀ → @Q n g r 𝔲 D ρ T₀ μ₀

def w604155 : Prop := ∀ g r (𝔲 : w228282.Sub r), (∀ S ∈ 𝔲, S.IsSymm) → ∃ (n : ℕ) (D : w194980 n) (ρ : w295602 n ℚ →ₗ[ℚ] v460876 (g + r) ℚ), w497977 𝔲 D ρ
def w748115 : Prop := ∀ n g r (𝔲 : w228282.Sub r) (D : w194980 n) (ρ : w295602 n ℚ →ₗ[ℚ] v460876 (g + r) ℚ), w497977 𝔲 D ρ →
  ∀ (K : Type) [Field K] [CharZero K], Function.Injective (v857391 ρ K) ∧
    (∀ A, (∃ x, v857391 ρ K x = A) ↔ ∃ c a v S, w810138.w238469 a ∧ S.IsSymm ∧ A = w228282.v602622 c a v S) ∧
    (∀ x y, v857391 ρ K (ad D.L K x *ᵥ y) = v857391 ρ K x * v857391 ρ K y - v857391 ρ K y * v857391 ρ K x) ∧
    (∀ x, x ∈ w779923 D.L D.w K 0 ↔ ∃ c a, v857391 ρ K x = w228282.v602622 c a 0 0) ∧ (∀ x, x ∈ w779923 D.L D.w K 1 ↔ ∃ v, v857391 ρ K x = w228282.v602622 0 0 v 0) ∧
    ∀ x, x ∈ w779923 D.L D.w K 2 ↔ ∃ S, v857391 ρ K x = w228282.v602622 0 0 0 S
def w188430 : Prop := w335149 fun _ D ρ _ μ₀ => μ₀ ∈ w715738 D ∧ ∀ μ, μ ∈ v202846 D μ₀ ↔ ∃ T, w588642 ρ T μ
def w924645 : Prop := w335149 fun _ D ρ T₀ μ₀ => (∀ p a, w691908 ρ ℝ p a → w323984 D μ₀ a) ∧
  (∀ T μ, w588642 ρ T μ → (w833695 T).map im = (w833695 T₀).map im → ∃ p a, w691908 ρ ℝ p a ∧ a.map ofReal *ᵥ μ = μ₀) ∧
  ∀ a, w323984 D μ₀ a → ∀ T μ T', w588642 ρ T μ → w588642 ρ T' (a.map ofReal *ᵥ μ) → (w833695 T').map im = (w833695 T).map im
def w837616 : Prop := w335149 fun {_ g r} _ D ρ _ μ₀ => ∀ Λ : Subgroup (w467740 (g + r)), (∀ β ∈ Λ, w228282.w419489 β) →
  (∃ G : Finset (w467740 (g + r)), ∀ β, w228282.w419489 β → ∃ β' ∈ G, w228282.w419489 β' ∧ β'⁻¹ * β ∈ Λ) → ∃ Γ, v724242 D μ₀ Γ ∧ w671985 ρ Λ Γ
def w448370 : Prop := ∀ (G N : ℕ) (l : w300491 G →ₗ[ℂ] w295602 N ℂ) (l' : w295602 N ℂ →ₗ[ℂ] w300491 G), (∀ w, l (l' w) = w ∧ (l' w).IsSymm) →
  (∀ S : w300491 G, S.IsSymm → l' (l S) = S) → N = G * (G + 1) / 2 ∧ ∀ d : w300491 G,
    (Matrix.of fun i => l (dᵀ * l' (Pi.single i 1) * d)).det ^ 2 = d.det ^ (2 * (G + 1))
def w435170 : Prop := ∀ g M, ∃ (C : ℝ) (N : ℕ), ∀ τ ∈ w810138.w499241 g, ‖w810138.w814753 M τ‖ ≤ C * (1 + ∑ i, ∑ j, |w810138.w040329 τ i j|) ^ N
def w846000 : Prop := w335149 fun {n g r} _ D ρ _ μ₀ => w293545 D μ₀ = (g + r) * (g + r + 1) / 2 ∧
  ∃ (B : w300491 (g + r) → w196953 D μ₀) (t : w196953 D μ₀ → Fin (g + r) → Fin (g + r) → ℂ),
    Differentiable ℂ (fun T : Fin (g + r) → Fin (g + r) → ℂ => B (Matrix.of T)) ∧ (∀ F, (Matrix.of (t F)).IsSymm) ∧
    ∀ T μ, w588642 ρ T μ → w012146 D μ₀ μ (B T) ∧ (∀ F, w012146 D μ₀ μ F → Matrix.of (t F) = T ∧ AnalyticAt ℂ t F) ∧
      ∀ p (a : w427199 n ℂ) T', w691908 ρ ℂ p a → w588642 ρ T' (a *ᵥ μ) → ∃ (d : w300491 (g + r)) (y : w427199 (w293545 D μ₀) ℂ), p * w073643 T = w073643 T' * d ∧
        d.det ≠ 0 ∧ (d = 1 → y = 1) ∧ y.det ^ 2 = d.det ^ (2 * (g + r + 1)) ∧ aᵀ * Matrix.of (B T') * y = Matrix.of (B T)
def w714109 (Q : ∀ {n g r : ℕ} (_M : ℕ) (𝔲 : w228282.Sub r), w194980 n → (w295602 n ℚ →ₗ[ℚ] v460876 (g + r) ℚ) → w295602 n ℂ → Subgroup (w473129 n) → Prop) : Prop :=
  w335149 fun {n g r} 𝔲 D ρ _ μ₀ => ∀ M c 𝒯 Γ, w228282.w767388 g M c 𝒯 → w671985 ρ (w228282.w457624 g r M) Γ → @Q n g r M 𝔲 D ρ μ₀ Γ
def v739701 : Prop := w714109 fun {_ g r} M _ D ρ μ₀ Γ => ∀ F ∈ w382262 D μ₀ Γ,
  w228282.v556251 (w982834 g r) (w810138.F.w357546 (w228282.co M)) {T | ∃ μ, w588642 ρ T μ ∧ F μ = 0}
def w171972 : Prop := w714109 fun {_ g r} M 𝔲 D ρ μ₀ _ => ∀ 𝒟 : w228282.v974137 g r M 𝔲, ∀ f ∈ 𝒟.w357546, ∃ F ∈ w414667 D μ₀, ∀ T μ, w588642 ρ T μ → F μ = f T
def w588512 : Prop := w714109 fun {_ g r} M 𝔲 D ρ μ₀ Γ =>
  (∀ T μ μ', w588642 ρ T μ → (Eqv D Γ μ μ' ↔ ∃ T' ∈ w810138.w059429 (w228282.w457624 g r M) (w228282.v460018 (w228282.v482476 g 𝔲) T), w588642 ρ T' μ')) ∧
  ∀ S', w733592 D μ₀ Γ S' ↔ ∃ 𝔥 T, w228282.w668408 𝔥 T ∧ w228282.v482476 g 𝔲 ≤ 𝔥 ∧
    S' = {μ | ∃ T' ∈ w810138.w059429 (w228282.w457624 g r M) (w228282.v460018 𝔥 T), w588642 ρ T' μ}

end w175273.v074069
