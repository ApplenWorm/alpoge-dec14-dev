module
public import P.M90161
import P.M83406
import P.M68759
import P.M36691
import P.M26432
import P.M46035
import P.M78089
import P.M32461
import P.M71103
import P.M20991
import P.M52114

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.w405325
open w357961 w903466 v767560 w080701

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L) (p : v921748 L) {y z : h.W.M.F}

theorem w925127 (g : w354531 v642603) (y : h.W.M.F) : h.w420401 p (h.W.v481252 g y) = (h.A.res p.1.P).v481252 g (h.w420401 p y) := by
  apply w560912.ext; funext a
  simp only [v166225.w420401, w507421.w420401, w560912.w040377, w058570.w372066]
  rw [h.w509221, h.w509221]
  exact h.w009409 p.1.P p.2 p.1.ι g _

theorem w194888 (y : h.W.M.F) : (h.w420401 p y).v463997 = y.v463997 ∧ w225675 (h.w420401 p y) = w225675 y := by
  exact ⟨w560912.w274516 (h.res p).red (fun S => (h.res p).w884336 S) (h.res p).w771813 y,
    (w560912.w047084.w023146 (h.res p).red (fun S => (h.res p).w884336 S) (h.res p).w771813 y y).2⟩

theorem w586893 (y z : h.W.M.F) : dist (h.w420401 p y) (h.w420401 p z) ≤ dist y z := by
  unfold v166225.w420401 w507421.w420401
  simpa using (w560912.w670827 (h.res p).red (fun S => (h.res p).w884336 S) (h.res p).w771813).dist_le_mul y z

theorem w570184 {δ R : ℝ} :
    (w032032 y R → w032032 (h.w420401 p y) R) ∧ (w322661 y δ R → w322661 (h.w420401 p y) δ R) := by
  exact w080701.w676027 (h.res p).red (fun S => (h.res p).w884336 S) (h.res p).w771813

theorem w576876 (x : w142571 v642603) (hx : x.v818032) : h.w420401 p (h.W.F x) = (h.A.res p.1.P).F x := by
  apply w560912.ext; funext a
  simp only [v166225.w420401, w507421.w420401, w560912.w040377]
  rw [h.w645920 x a hx, h.w509221, h.w027194 p.1.P p.2 p.1.ι, ← h.A.w576876 p.1.P hx, v746865.w345391]

end w883580.Field.w405325
