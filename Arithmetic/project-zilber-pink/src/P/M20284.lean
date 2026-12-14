import P.M29136

noncomputable section
namespace w439130.v262029.v819083.w964330
open MvPolynomial NumberField w351061 w439130.V w439130.V.w618655 w439130.V.v817492 w439130.V.v817492.w548160
open w439130.V.w214750.v126221 (subst)
open w439130.v274497 (w588642 v319926)
open Fintype (card)

def w042151 {F K γ : Type} [Field F] [Field K] [Algebra F K] {s : ℕ} (c : γ → F) (T : Fin s → K) (Θ : K)
    (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : Prop :=
  ∀ (δ : Type) (d : δ → F), w972680.v896987 (algebraMap F K ∘ Sum.elim c d) T Θ
    (W.map (rename (Sum.map Sum.inl id)).toRingHom)

def w606290 (a : ℕ) (G : ℕ → ℕ) : Prop := ∀ (F γ σ : Type) [Field F] [NumberField F] [Fintype γ]
  [Fintype σ] [DecidableEq σ] (s r g : ℕ) (𝒮 : w156643 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)
  (c : γ → F) (t : Fin s → F) (ϑ : F) (H : ℝ) (K : Type) [Field K] [Algebra F K] (T : Fin s → K) (Θ : K),
  card σ + r ≤ a → 𝒮.v074912 ρ g → 1 ≤ H → (∀ k, ht (c k) ≤ H) → 𝒮.v703907 c t ϑ → AlgebraicIndependent F T →
  w930919 (algebraMap F K ∘ c) T Θ 𝒮.W = 0 → w042151 c T Θ 𝒮.W →
  ∀ (E : Type) [Field E] [Algebra F E] (z : Fin (card σ) → γ → F) (t₀ : Fin s → E) (w741417 : E) (h : ℝ),
    (∀ b k, ht (z b k) ≤ h) → 𝒮.v703907 (algebraMap F E ∘ c) t₀ w741417 →
    𝒮.v862333 (algebraMap F E ∘ c) t₀ w741417 (fun b k => algebraMap F E (z b k)) →
      w739731 (G g) (G g * (H + |h|)) t ∨ 𝒮.v862333 c t ϑ z

def w624565 : Prop := w570292 → ∀ a G, w976274 a G → w410229 G^[3] →
  w606290 a G^[4]
end w439130.v262029.v819083.w964330
