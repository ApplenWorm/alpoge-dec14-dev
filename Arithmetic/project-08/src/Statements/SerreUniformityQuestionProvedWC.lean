import Statements.SerreUniformityQuestion
import P.M78024

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem w245239.w685450 : @SerreUniformityQuestion.SerreUniformity = @_root_.w231594 := rfl

theorem w245239.w118672 : SerreUniformityQuestion.SerreUniformity = (type_of% @w853550) :=
  w245239.w685450

theorem w245239.w765667 : SerreUniformityQuestion.SerreUniformity := w245239.w118672.mpr @w853550
