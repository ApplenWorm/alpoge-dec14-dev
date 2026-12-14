import Statements.AbcInequalityRationals
import P.M51623

set_option smartUnfolding false in
theorem w072955.w685450 :
    @AbcInequalityRationals.AbcStatement.naturalRadical = @_root_.w351061.w856042 ∧
    @AbcInequalityRationals.AbcStatement.NaturalInequalityAt = @_root_.w351061.w481361 ∧
    @AbcInequalityRationals.AbcStatement.tower = @_root_.w351061.w719260 ∧
    @AbcInequalityRationals.AbcStatement.AbcInequality = @_root_.w351061.w773498 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem w072955.w118672 :
    AbcInequalityRationals.Statement = (type_of% w439130.w398142) :=
  rfl

theorem w072955.w765667 : AbcInequalityRationals.Statement :=
  w439130.w398142
