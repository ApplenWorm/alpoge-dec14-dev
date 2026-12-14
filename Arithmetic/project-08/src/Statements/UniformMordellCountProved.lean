import Statements.UniformMordellCountDefinitions
import P.M25770

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace w958279

theorem bound : @UniformMordellCount.Arithmetic.CurveBounds.degreeBound = @_root_.w439130.w839823.w565234 := rfl

theorem w118672 : UniformMordellCount.Statement ↔ (type_of% @_root_.w439130.w285463.w137155) := by
  unfold UniformMordellCount.Statement
  rw [bound]
  exact w282237.points _

theorem w765667 : UniformMordellCount.Statement := w118672.mpr _root_.w439130.w285463.w137155

end w958279

end
