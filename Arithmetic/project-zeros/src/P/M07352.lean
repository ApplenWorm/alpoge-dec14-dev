module

public import P.M45825
import P.M34807
import P.M62551
import P.M13429

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w566687

open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w297391 (w : v690086.w178017 L) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {T : w131897 → Γ} {T' : w131897 → Δ}
    (hT : w369767 (v908891 T T')) {x x' u u' : w.W.M.F} (hx : v050344 T x) (hx' : v050344 T x') (hu : v050344 T' u)
    (hu' : v050344 T' u') (w254376 : w521195 x) (w832026 : w521195 x') (w506213 : w521195 u) (w909123 : w521195 u') :
    (x ⊞₂ u) ⊞₂ (x' ⊞₂ u') = (x ⊞₂ x') ⊞₂ (u ⊞₂ u') ∧ w530770 (x ⊞₂ u) (x' ⊞₂ u') = w530770 x x' + w530770 u u' := by
  haveI := w.toExt.w175832
  have hI := w115140.w882778 hT
  have hxx' : w521195 (x ⊞₂ x') :=
    ((w883580.Field.v690086.w763190.w150268 w.tov166225 T).box x ⟨hx, w254376⟩ x' ⟨hx', w832026⟩).2
  obtain ⟨-, hip, w046396⟩ := w986775 (W := w.W) hI w254376 w832026 hxx' hx hx' hu hu'
  exact ⟨w046396, hip⟩

end w920300.w566687

end
