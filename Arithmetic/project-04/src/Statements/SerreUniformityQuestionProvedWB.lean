import Statements.SerreUniformityQuestion
import P.M83833

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem w764040.w685450 : @SerreUniformityQuestion.StrongUniformity = @_root_.w882379 := rfl

theorem w764040.w118672 : SerreUniformityQuestion.StrongUniformity = (type_of% @w849015) :=
  w764040.w685450

theorem w764040.w765667 : SerreUniformityQuestion.StrongUniformity := w764040.w118672.mpr @w849015
