module

public import P.M26907
public import P.M24212

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w920300

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w535383

theorem w320243 (w : w883580.Field.v690086.w178017 L) {y z w601901 w794696 : w.W.M.F} {R₁ R₂ B₁ B₂ ε₁ ε₂ δ : ℝ}
    (hy : w.IsRat y R₁ B₁) (hz : w.IsRat z R₂ B₂) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) (hN : w521195 (w601901 ⊞₂ w794696))
    (hd₁ : dist y w601901 ≤ ε₁) (hd₂ : dist z w794696 ≤ ε₂) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ∃ u : w.W.M.F, w.IsRat u (w.w809109 * (R₁ + R₂ + 1))
        (B₁ + B₂ + 2 * w.w809109 * (R₁ + R₂ + 1) * Real.log (2 * (R₁ + R₂ + 1) / δ)) ∧
      w225675 (w962033 u) ≤ δ ∧ dist u (w601901 ⊞₂ w794696) ≤ 4 * (w.w809109 + 1) * (ε₁ + ε₂ + 5 * δ) := by
  exact w286308 w hy hz hR₁ hR₂ hN hd₁ hd₂ hδ hδ1

end w535383

end w920300
