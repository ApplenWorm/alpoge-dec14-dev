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

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w241133

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017}

private theorem w503720 {Γ : Type} [Fintype Γ] (θ : ℝ≥0) {X : w131897 → Γ} (hX : w369767 X)
    {v : w.A.M.F} (w573381 : v050344 X v) :
    v036057 w.A.tow058570 θ (v ⊞₂ θ • w851296 w.A.tow058570 X) = v := by
  obtain ⟨B, hB⟩ := w368836.w763413 hX
  have w369937 : v050344 X (θ • w851296 w.A.tow058570 X) := (w140289 X).1.smul θ _ (w866599 hX.1)
  have hu : v050344 X (v ⊞₂ θ • w851296 w.A.tow058570 X) := (w140289 X).1.box _ w573381 _ w369937
  rw [w705388 hB hu θ, ← w036615.Is.top (W := w.A.tow058570) hB]
  have w825371 : B.top w.A.tow058570 ⊞₂ B.v480196 w.A.tow058570 = 0 := w036615.w224517 B
  have hp : w478944 (B.top w.A.tow058570) (B.v480196 w.A.tow058570) v :=
    w352282.w044284 (w352282.w576648 hB w573381)
  have h1 := (w478944.w920465 w825371 hp 0 θ).2
  rw [zero_add, w903466.v720974, w903466.w360789] at h1
  rw [h1]
  exact w894829.w340780 (w140289 X).1 (w140289 X).2 w573381 (fun v _ => le_rfl) (w206583 _).ge

theorem w317564 {Γ : Type} [Fintype Γ] (y : w889322 w Γ) (K : ℝ≥0) :
    v477383.w623087 (v477383.w145985 K (v477383.add (y.smul K) (w889322.w780036 K))) (y.smul K) 0 := by
  intro X hX
  have w573381 : v050344 X ((y.smul K).Y X) := (y.smul K).fix X hX
  have h : (v477383.w145985 K (v477383.add (y.smul K) (w889322.w780036 K))).Y X = (y.smul K).Y X :=
    w503720 K hX w573381
  rw [h, dist_self]

end w920300.Filter.w241133
