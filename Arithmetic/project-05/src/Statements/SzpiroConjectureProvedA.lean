import Statements.SzpiroConjecture
import P.M52474
import P.M25538

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

set_option smartUnfolding false in
theorem w307933.w280367 : @SzpiroConjecture.AbcStatement.tower = @_root_.w351061.w719260 := rfl

theorem w307933.w685450 :
    @SzpiroConjecture.Corollaries.DivAt = @_root_.w387988.w601363 ∧
    @SzpiroConjecture.Corollaries.IntegralAt = @_root_.w387988.w737083 ∧
    @SzpiroConjecture.Corollaries.IsModelAt = @_root_.w387988.w116968 ∧
    @SzpiroConjecture.Corollaries.minDiscOrd = @_root_.w387988.w029572 ∧
    @SzpiroConjecture.Corollaries.condExp = @_root_.w387988.v405730 ∧
    @SzpiroConjecture.Corollaries.logMinDisc = @_root_.w387988.w072606 ∧
    @SzpiroConjecture.Corollaries.logTameCond = @_root_.w387988.w372971 ∧
    @SzpiroConjecture.Corollaries.szpiroIndex = @_root_.w387988.w865801 ∧
    @SzpiroConjecture.Corollaries.szpiroFieldSharpConst = @_root_.w387988.w155440 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem w307933.w112026 : @SzpiroConjecture.Arithmetic.ExplicitConstantsForm.sharpConstant = @_root_.w439130.w363232.w221412 := by
  funext d n
  unfold SzpiroConjecture.Arithmetic.ExplicitConstantsForm.sharpConstant _root_.w439130.w363232.w221412
  rw [w307933.w280367]

theorem w307933.w326862 : @SzpiroConjecture.Corollaries.SzpiroFieldSharpWith = @_root_.w387988.w482761 := rfl

theorem w307933.w595864 : @SzpiroConjecture.Corollaries.szpiroFieldSharpConst = @_root_.w387988.w155440 := rfl

theorem w307933.w118672 :
    SzpiroConjecture.OverField = (type_of% (@w439130.w276051.w460399.w336477).1) ∧
    SzpiroConjecture.ConstantComputable = (type_of% @w439130.w276051.w141059.w229061) := by
  unfold SzpiroConjecture.OverField SzpiroConjecture.ConstantComputable
  rw [w307933.w112026, w307933.w326862, w307933.w595864]
  exact ⟨rfl, rfl⟩

theorem w307933.w765667 : SzpiroConjecture.OverField ∧ SzpiroConjecture.ConstantComputable :=
  ⟨w307933.w118672.1.mpr (@w439130.w276051.w460399.w336477).1,
    w307933.w118672.2.mpr @w439130.w276051.w141059.w229061⟩
