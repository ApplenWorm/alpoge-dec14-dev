module
public import P.M26888

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure w202108 (w : w178017 L) (c c₂ cF : ℕ) (sc : w816080) (g : w566519) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (iA w563421 : κ → ℕ) (S : κ → v088177 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.w464112 sc (q α) (fun τ' => (w148808 σ (g.w368565 (iA α) (w563421 α)) (S α) τ').w321324))
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] (X : ∀ α, w131897 → w778835 w.D (q α))
    (V : ∀ α, w131897 → Θ α) (Ps : Finset (v921748 L)) where
  sc₂ : w816080
  inner : w960510 w sc sc₂ g c₂ cF
  lv : w467815 w c sc sc₂ g σ iA w563421 S q J X V Ps
  ctx : ∀ p ∈ Ps, w446630 w c₂ cF sc₂ (w477810 g sc.T) sc.T σ p κ
  w600412 : ∀ p (hp : p ∈ Ps), (ctx p hp).iA = iA
  w565914 : ∀ p (hp : p ∈ Ps), (ctx p hp).Γ = w263051 (w147085 p) (w685664 g sc.T)
  w033691 : ∀ p (hp : p ∈ Ps), (ctx p hp).w702867 (w115894 (Ps := Ps) g sc.T sc.n q) (w652656 g σ sc.n iA w563421 S)

end w883580.Field.v690086.w993584
