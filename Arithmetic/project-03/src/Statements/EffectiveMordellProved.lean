import Statements.EffectiveMordellDefinitions
import P.M87023
import P.M01366

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace w739354

theorem w924706 : EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus ↔ _root_.w439130.w285463.w878431 :=
  forall_congr' fun G => iff_congr Iff.rfl (and_congr Iff.rfl (w822756.model G))

theorem w118672 : EffectiveMordell.Statement ↔
    ((type_of% @_root_.w439130.w180618.w284285) ∧ (type_of% @_root_.w439130.w285463.w924706)) :=
  and_congr (Iff.of_eq w822756.w685450.2.2.2.2.2.1) w924706

theorem w765667 : EffectiveMordell.Statement :=
  w118672.mpr ⟨_root_.w439130.w180618.w284285, _root_.w439130.w285463.w924706⟩

theorem row : EffectiveMordell.JointStatement := w822756.row w765667

end w739354

end
