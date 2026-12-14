import P.M71333
import P.M66545
import P.M55684

noncomputable section
namespace w439130.v262029.v819083.w964330
open MvPolynomial NumberField w351061 w439130.V w439130.V.w618655 w439130.V.v817492 w439130.V.v817492.w548160
open w439130.V.w214750.v126221 (subst)
open w439130.v274497 (w588642 v319926)
open Fintype (card)

def w410229 (G : ℕ → ℕ) : Prop := ∀ (F γ : Type) [Field F] [NumberField F] [Fintype γ] (s g : ℕ)
  (W f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (c : γ → F) (H : ℝ) (K : Type) [Field K] [Algebra F K]
  (T : Fin s → K) (Θ : K) (t : Fin s → F) (ϑ : F), card γ ≤ g → W.Monic → w596923 g W → w596923 g f →
  1 ≤ H → (∀ k, ht (c k) ≤ H) → AlgebraicIndependent F T → w930919 (algebraMap F K ∘ c) T Θ W = 0 →
  w972680.v896987 (algebraMap F K ∘ c) T Θ W → w930919 (algebraMap F K ∘ c) T Θ f ≠ 0 →
  w930919 c t ϑ W = 0 → w739731 (G g) (G g * H) t ∨ w930919 c t ϑ f ≠ 0

def w038515 : Prop := w570292 → ∀ a G, w976274 a G → w481856 G → w332159 G → w410229 G^[3]
end w439130.v262029.v819083.w964330
