import Statements.AbcInequalityFields
import P.M30189
import P.M23062
import P.M26645
import P.M79240

set_option smartUnfolding false in
theorem w490576.w685450 :
    @AbcInequalityFields.AbcStatement.absoluteLogHeight = @_root_.w351061.ht ∧
    @AbcInequalityFields.AbcStatement.logarithmicRadical = @_root_.w351061.w647290 ∧
    @AbcInequalityFields.AbcStatement.tower = @_root_.w351061.w719260 ∧
    @AbcInequalityFields.AbcStatement.SharpInequalityAt = @_root_.w351061.w725609 ∧
    @AbcInequalityFields.AbcStatement.SharpInequalityAllDegrees = @_root_.w351061.w247849 ∧
    @AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree = @_root_.w439130.w078010.w754962 ∧
    @AbcInequalityFields.Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree = @_root_.w439130.w906888.v992012.w311916 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem w490576.w118672 :
    AbcInequalityFields.Statement = ((type_of% (w439130.v274497.w180504 w439130.v274497.w290036)) ∧
      (type_of% w439130.w078010.w681638) ∧
      (type_of% w439130.w906888.v992012.w737428)) :=
  rfl

theorem w490576.w765667 : AbcInequalityFields.Statement :=
  ⟨(w439130.v274497.w180504 w439130.v274497.w290036),
    w439130.w078010.w681638,
    w439130.w906888.v992012.w737428⟩
