import Statements.SerreUniformityQuestion
import P.M10056

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem w041520.w685450 : @SerreUniformityQuestion.SerreUniformityRatAbove = @_root_.w049030 := rfl

theorem w041520.w118672 : SerreUniformityQuestion.SerreUniformityRatAbove (2 ^ 2 ^ 161) = (type_of% @w436976) :=
  congrFun w041520.w685450 (2 ^ 2 ^ 161)

theorem w041520.w765667 : SerreUniformityQuestion.SerreUniformityRatAbove (2 ^ 2 ^ 161) := w041520.w118672.mpr @w436976
