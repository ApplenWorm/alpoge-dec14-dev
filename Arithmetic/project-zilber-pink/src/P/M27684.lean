module
public import P.M28274
public import P.M28603
public import P.M87467
public import P.M11483
public import P.M47972

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

namespace w178017
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

theorem w795590 (p : v921748 L) {Γ₁ : Type} {W₁ : w131897 → Γ₁} (hW₁ : Loc W₁) {κ : Type} [Fintype κ] [DecidableEq κ]
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] {V : ∀ α, w131897 → Θ α} (hV : w369767 fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) {Λ : w.W.M.F} (hΛ : w521195 Λ) (w961707 : w080701.v050344 W₁ Λ)
    {Γ : κ → Type} {E : ∀ α, w131897 → Γ α} (hE : ∀ α, w704569 (E α) W₁) (w952469 : w380137 E) (s : κ → ℝ≥0) :
    (w.v485645 p).b (Λ ⊞₂ w851296 w.W fun o α => V α o)
        ((w.v485645 p).v885041 (w883580.w392675 w.W (fun α => v908891 (E α) (V α)) s)) ≤
      (w.v485645 p).b Λ ((w.v485645 p).v885041 (w883580.w392675 w.W E s)) +
        ∑ α, (s α : ℝ) * Real.log (Fintype.card (Θ α)) := by
  have h1 := w590952.w851520 w p hW₁ hV hVW hΛ w961707 hE w952469 s
  have h2 := w590952.w370088 w p hW₁ hV hVW hΛ w961707 hE w952469 s
  linarith

end w178017

end w883580.Field.v690086
