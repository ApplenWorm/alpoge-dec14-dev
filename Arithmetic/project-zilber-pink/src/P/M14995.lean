module
public import P.M33057
public import P.M51302
public import P.M72815

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w429240 (w : w178017 L) (ω : v052466) (hω : w.w231743 ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.w809109 ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R R' B B' : ℝ} (hR : R ≤ S) (hR' : R' ≤ S) (hB : B ≤ S) (hB' : B' ≤ S)
    (hΛ : S ^ 10 ≤ ω.Λ) {y z : w.W.M.F} (hy : w.IsRat y R B) (hz : w.IsRat z R' B') :
    ∃ v, w.IsRat v (R + R' + δ) (B + B' + 10 * w.w809109 * (R + R' + 1) * Real.log S) ∧ dist v (y ⊞₂ z) ≤ δ ∧
      ω.w953472 δ fun P => dist (w.v040221 P v) (w.v040221 P y ⊞₂ w.v040221 P z) ≤ δ ∧
        dist y z ≤ dist (w.v040221 P y) (w.v040221 P z) + δ := by
  obtain ⟨v, h1, h2, -, h3⟩ := w453803 w ω hω hS hc hδ hδ₁ hR hR' hB hB' hΛ hy hz
  exact ⟨v, h1, h2, h3⟩

end w883580.Field.v690086
