module
public import P.M05742
public import P.M81457

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w925054
open w357961 w357961.w080701 w357961.w560388 w903466 w357961.w904492 w920300.w047857

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n r : ℕ}
  {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}

theorem w550278 {Γ : Type} {Y : w131897 → Γ} (hY : Loc Y) {ξ ζ : w250134 p W.M}
    (hξ : ∀ s, v050344 Y (ξ.v892529 s)) (hζ : ∀ u : W.M.F, w406324 u → 0 ≤ w530770 (w628217.w220534 _ u) ζ) : 0 ≤ w530770 ξ ζ := by
  haveI : Infinite (OnePoint (w702044 p)) := Infinite.of_injective _ OnePoint.coe_injective
  have hlim := w628217.w784594 (ξ := ξ) (η := ζ)
  refine ge_of_tendsto hlim (Filter.Eventually.of_forall fun s => ?_)
  have h1 := w628217.w024730 (ξ := w628217.w220534 (w143928.v254319 (w702044 p) p) (ξ.v892529 s)) (η := ζ) (s := s)
  rw [w628217.w714518] at h1
  exact (hζ _ ((hξ s).w982659 hY)).trans h1

end w920300.w047857.w925054
