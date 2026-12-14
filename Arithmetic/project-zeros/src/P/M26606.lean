module
public import P.M03453

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w990366.w027765

open w883580 w357961 w357961.w080701 w903466

theorem w834302 {w : w883580.w178017} (a b s p : w.A.M.F) {δ ε : ℝ}
    (hd : dist (a ⊞₂ p) (b ⊞₂ p) ≤ δ) (he : dist (a ⊞₂ s) (a ⊞₂ b) ≤ ε)
    (h1 : w530770 (a ⊞₂ p) (a ⊞₂ s) = w225675 a ^ 2 + w530770 p s) (h2 : w530770 (a ⊞₂ p) a = w225675 a ^ 2)
    (h3 : w530770 (b ⊞₂ p) b = w225675 b ^ 2) (hab : w225675 b = w225675 a) :
    w225675 a ^ 2 - w225675 a * δ - w225675 (a ⊞₂ p) * ε ≤ w530770 p s := by
  have w674330 := w828581 (a ⊞₂ p) a b
  have w399631 := w366186 b (a ⊞₂ p) (b ⊞₂ p)
  have w514551 := w366186 (a ⊞₂ p) (a ⊞₂ s) (a ⊞₂ b)
  rw [w044525 b (a ⊞₂ p), w044525 b (b ⊞₂ p), h3, hab] at w399631
  have w055743 := w603083 a
  have hδ : w225675 a * dist (a ⊞₂ p) (b ⊞₂ p) ≤ w225675 a * δ := mul_le_mul_of_nonneg_left hd w055743
  have hε : w225675 (a ⊞₂ p) * dist (a ⊞₂ s) (a ⊞₂ b) ≤ w225675 (a ⊞₂ p) * ε :=
    mul_le_mul_of_nonneg_left he (w603083 _)
  have a2 := abs_le.1 w399631
  have a3 := abs_le.1 w514551
  rw [h1] at a3
  linarith [a2.1, a2.2, a3.1, a3.2]

end w920300.v468098.w990366.w027765
