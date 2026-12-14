module
public import P.M09459

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v645707
open MvPolynomial w351061 w439130.V w439130.V.w618655 w439130.V.v817492
open Fintype (card)

variable (a : ℕ) (G : ℕ → ℕ)

def w410229 : Prop := ∀ (γ : Type) [Fintype γ] (s g : ℕ) (W f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (c : γ → ℚ) (H : ℝ) (K : Type) [Field K] [CharZero K] (T : Fin s → K) (Θ : K) (t : Fin s → ℚ) (ϑ : ℚ),
  card γ ≤ g → W.Monic → w596923 g W → w596923 g f → 1 ≤ H → (∀ k, ht (c k) ≤ H) →
  AlgebraicIndependent ℚ T → w930919 (algebraMap ℚ K ∘ c) T Θ W = 0 → w972680.v896987 (algebraMap ℚ K ∘ c) T Θ W →
  w930919 (algebraMap ℚ K ∘ c) T Θ f ≠ 0 → w930919 c t ϑ W = 0 →
    w739731 (G g) (G g * H) t ∨ w930919 c t ϑ f ≠ 0

def w470080 : Prop := ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] (s r g : ℕ)
  (𝒮 : w156643 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (t : Fin s → ℚ) (ϑ : ℚ) (H : ℝ)
  (K : Type) [Field K] [CharZero K] (T : Fin s → K) (Θ : K), card σ + r ≤ a → 𝒮.v074912 ρ g → 1 ≤ H →
  (∀ k, ht (c k) ≤ H) → 𝒮.v703907 c t ϑ → AlgebraicIndependent ℚ T → w930919 (algebraMap ℚ K ∘ c) T Θ 𝒮.W = 0 →
  w972680.v896987 (algebraMap ℚ K ∘ c) T Θ 𝒮.W → ∀ (E : Type) [Field E] [CharZero E] (z : Fin (card σ) → γ → ℤ)
    (t₀ : Fin s → E) (w741417 : E) (h : ℝ), (∀ b k, ht (z b k : ℚ) ≤ h) → 𝒮.v703907 (algebraMap ℚ E ∘ c) t₀ w741417 →
    𝒮.v862333 (algebraMap ℚ E ∘ c) t₀ w741417 (fun b k => (z b k : E)) →
      w739731 (G g) (G g * (H + |h|)) t ∨ 𝒮.v862333 c t ϑ fun b k => (z b k : ℚ)

def w038515 : Prop := ∀ a G, w976274 a G → w481856 G → w332159 G → w410229 G^[3]
def w265695 : Prop := ∀ a G, w976274 a G → w410229 G^[3] → w470080 a G^[6]

end w439130.v262029.w988133.v645707
