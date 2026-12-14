import Statements.AbcInequalityRelative
import P.M25374

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace w079092

theorem w394553 : @AbcInequalityRelative.AbcStatement.absoluteLogHeight = @_root_.w351061.ht := rfl
theorem w071628 : @AbcInequalityRelative.AbcStatement.logarithmicRadical = @_root_.w351061.w647290 := rfl
theorem w010118 : @AbcInequalityRelative.Arithmetic.ConstantSlope.AllFieldsAt = @_root_.w439130.Flat.w297938 := rfl
theorem w501384 : @AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeTwoWith = @_root_.w439130.Flat.w780692 := rfl
theorem w439580 : @AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeOneWith = @_root_.w439130.Flat.w915987 := rfl
theorem w905083 : @AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeTwoExplicit = @_root_.w439130.Flat.w377971 := rfl
theorem w269735 : @AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeOneExplicit = @_root_.w439130.Flat.w702975 := rfl

theorem w118672 : AbcInequalityRelative.AllDegrees = (_root_.w439130.Flat.w377971 ∧ _root_.w439130.Flat.w702975) := rfl

theorem w765667 : AbcInequalityRelative.AllDegrees := Eq.mpr w118672 (⟨_root_.w439130.Flat.w371920, _root_.w439130.Flat.w166037⟩ : _root_.w439130.Flat.w377971 ∧ _root_.w439130.Flat.w702975)

end w079092
