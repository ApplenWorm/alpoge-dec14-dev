import P.M48804
import P.M91724
import P.M34354
import P.M67242
import P.M27481
import P.M81379
import P.M40339
import P.M14158
import P.M86174
import P.M54134
import P.M09593
import P.M13555
import P.M39201
import P.M66801

namespace w439130.One
open w439130.V w439130.V.v817492 w439130.V.w618655

theorem w226247 (model : w055664) : w018983 :=
  ⟨w167067, w985723, w902056, w624528, model, w691151⟩

open w439130.w966260.w930355 in
theorem w554240 : w393822 v633830.w888053 := fun _ _ _ _ _ _ S hd hX hdb hrel =>
  v633830.w785689 w848758 w220073 w557204 w076995 w364708
    (w658738 w220073 (w629616 w557204)) (fun _ => le_rfl) S hd hX hdb hrel

theorem w384351 (step : v155653) : w351061.w247849 := fun d n F _ _ hF x h0 h1 =>
  (w113920 w554240 w966260.w930355.w550754 w966260.w930355.w934095
    step d n F hF x h0 h1).trans (add_le_add le_rfl (Nat.cast_le.2 (w753731 d n)))

theorem w825847 : w351061.w247849 ↔ w351061.w051818 := Iff.rfl

end w439130.One
