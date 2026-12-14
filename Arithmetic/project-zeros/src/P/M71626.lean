module
public import P.M08298
import P.M26407
import P.M62551
import P.M88747
import P.M28661
import P.M68071
import P.M31879
import P.M50030
import P.M30734
import P.M94947
import P.M19375
import P.M10674
import P.M65838

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v359527.w134787.w377994

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {Γ : Type} [Fintype Γ]

theorem w419225 (Z : w131897 → Γ) (c : ℝ≥0) (z : w.A.M.F) : w831599 Z (c • z) = c • w831599 Z z := by
  have hp := w304560 (w140289 Z).1 (w140289 Z).2 z
  have hp1 : v050344 Z (w831599 Z z) := hp.1
  have hp2 : w530770 z (w831599 Z z) = w225675 (w831599 Z z) ^ 2 := hp.2.1
  have hp3 : ∀ u, v050344 Z u → w530770 z u ≤ w530770 (w831599 Z z) u := fun u hu => hp.2.2.1 u hu
  refine w894829.w340780 (w140289 Z).1 (w140289 Z).2 ((w140289 Z).1.smul c _ hp1)
    (fun v w573381 => ?_) ?_
  · rw [w903466.w126598, w903466.w126598]
    exact mul_le_mul_of_nonneg_left (hp3 v w573381) (NNReal.coe_nonneg c)
  · rw [w903466.w889675, w903466.w335579, hp2]
    exact le_of_eq (by ring)

theorem w767635 {X : w131897 → Γ} (hX : w369767 X) {u : w.A.M.F} (hu : v050344 X u) (θ c : ℝ≥0) :
    v036057 w.A.tow058570 (c * θ) (c • u) = c • v036057 w.A.tow058570 θ u := by
  obtain ⟨B, hB⟩ := w368836.w763413 hX
  have hcu : v050344 X (c • u) := (w140289 X).1.smul c _ hu
  rw [w705388 hB hcu (c * θ), w705388 hB hu θ, mul_smul, ← w903466.w658576, w419225]

theorem w753995 (c θ : ℝ≥0) (y : w889322 w Γ) :
    w623087 (w145985 (c * θ) (w889322.smul c y)) (w889322.smul c (w145985 θ y)) 0 := by
  intro X hX
  show dist (v036057 w.A.tow058570 (c * θ) (c • y.Y X)) (c • v036057 w.A.tow058570 θ (y.Y X)) ≤ 0
  rw [w767635 hX (y.fix X hX) θ c, dist_self]

end w920300.v359527.w134787.w377994
