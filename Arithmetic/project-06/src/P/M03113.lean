import P.M20284
import P.M58243

namespace w439130.v819083
open w439130.V w439130.V.w618655 w439130.V.v817492

def w406456 : Prop := w214750.v126221.w030355 → ∀ a G G', v155653 a G G' → w332159 G →
  w737740 a G → v717933 a G → w481856 G → w925430 a G → w934016 a G'

end w439130.v819083

noncomputable section
namespace w439130.v262029.v819083.w964330
open MvPolynomial NumberField w351061 w439130.V w439130.V.w618655 w439130.V.v817492 w439130.V.v817492.w548160
open w439130.V.w214750.v126221 (subst)
open w439130.v274497 (w588642 v319926)
open Fintype (card)

def w681319 (a : ℕ) (G : ℕ → ℕ) : Prop := ∀ (F K γ : Type) [Field F] [NumberField F] [Fintype γ] [Field K]
  [Algebra F K] (s g : ℕ) (c : γ → F) (T : Fin s → K) (Θ : K) (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (H : ℝ),
  s ≤ a → card γ ≤ g → W.Monic → w596923 g W → 1 ≤ H → (∀ k, ht (c k) ≤ H) → AlgebraicIndependent F T →
  w930919 (algebraMap F K ∘ c) T Θ W = 0 → w972680.v896987 (algebraMap F K ∘ c) T Θ W →
    ∃ (δ : Type) (_ : Fintype δ) (d : δ → F) (W₁ : Polynomial (MvPolynomial ((γ ⊕ δ) ⊕ Fin s) ℤ)),
      W₁.Monic ∧ card δ ≤ G g ∧ w596923 (G g) W₁ ∧ (∀ k, ht (d k) ≤ G^[3] g * H) ∧
      w930919 (algebraMap F K ∘ Sum.elim c d) T Θ W₁ = 0 ∧
      w972680.v896987 (algebraMap F K ∘ Sum.elim c d) T Θ W₁ ∧ w042151 (Sum.elim c d) T Θ W₁

def w773706 : Prop := ∀ a G, w976274 a G → w332159 G → w925430 a G → w681319 a G

def w314058 : Prop := w570292 → w675809 → (∀ G, w332159 G → w885648 G) →
  w727857 → w281190 → w104271 → w773706 → w038515 → w624565 →
  w439130.v819083.w406456

end w439130.v262029.v819083.w964330
