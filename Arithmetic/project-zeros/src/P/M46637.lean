module

public import P.M48366
public import P.M08298
public import P.M62066

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824.w523470

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}


theorem w317919 (w872185 : w551197 w sc q (fun m μ => min (a m μ) θ)) (w791017 : w551197 w sc q' (fun m μ => a m μ - θ))
    {Z : w131897 → ZMod q} {X' : w131897 → ZMod q'} (w437781 : w369767 fun o => (Z o, X' o)) :
    w831599 Z (w872185.Y Z ⊞₂ θ • w851296 w.A.tow058570 X' ⊞₂ w791017.Y X') = w872185.Y Z := by
  have w512847 : w369767 Z := w369767.v206528 w437781
  have hX' : w369767 X' := w369767.snd w437781
  have hI : Indep Z X' := w369767.v255836 w437781
  have hx : v050344 Z (w872185.Y Z) := w872185.fix Z w512847
  have w254376 : w521195 (w872185.Y Z) := w518011 (w872185.mean Z w512847)
  have hy : v050344 X' (θ • w851296 w.A.tow058570 X') := (w140289 X').1.smul θ _ (w866599 hX'.1)
  have hz : v050344 X' (w791017.Y X') := w791017.fix X' hX'
  have w974297 : w521195 (θ • w851296 w.A.tow058570 X' ⊞₂ w791017.Y X') :=
    w518011 (by rw [w661912]; exact w639029 θ id w791017.tow889322 X' hX')
  rw [w901145 hI w254376 hx hy hz, w661912,
    w106827 hI.symm (fun _ _ e => e) w974297 ((w140289 X').1.box _ hy _ hz) hx]
  exact v767560.w999090 ((w140289 Z).1.w014900 (w140289 Z).2) hx

end w920300.w648824.w523470
