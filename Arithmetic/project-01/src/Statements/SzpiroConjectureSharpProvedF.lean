import Statements.SzpiroConjectureSharp
import P.M62298

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem w791800.w685450 :
    @SzpiroConjectureSharp.AbcStatement.absoluteLogHeight = @_root_.w351061.ht ∧
    @SzpiroConjectureSharp.Corollaries.DivAt = @_root_.w387988.w601363 ∧
    @SzpiroConjectureSharp.Corollaries.IntegralAt = @_root_.w387988.w737083 ∧
    @SzpiroConjectureSharp.Corollaries.IsModelAt = @_root_.w387988.w116968 ∧
    @SzpiroConjectureSharp.Corollaries.minDiscOrd = @_root_.w387988.w029572 ∧
    @SzpiroConjectureSharp.Corollaries.condExp = @_root_.w387988.v405730 ∧
    @SzpiroConjectureSharp.Corollaries.logMinDisc = @_root_.w387988.w072606 ∧
    @SzpiroConjectureSharp.Corollaries.logTameCond = @_root_.w387988.w372971 ∧
    @SzpiroConjectureSharp.Corollaries.jInv = @_root_.w387988.w420111 ∧
    @SzpiroConjectureSharp.Corollaries.naiveCurveHeight = @_root_.w387988.w021869 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem w791800.w903619 : @SzpiroConjectureSharp.Corollaries.SzpiroFieldSharpWith = @_root_.w387988.w482761 := rfl

theorem w791800.w986897 : @SzpiroConjectureSharp.Corollaries.JInvariantHeightFieldSharpWith = @_root_.w387988.w547942 := rfl

theorem w791800.w231227 : @SzpiroConjectureSharp.Corollaries.GeneralisedSzpiroFieldSharpWith = @_root_.w387988.w405191 := rfl

theorem w791800.w118672 : SzpiroConjectureSharp.OverField = (type_of% @w439130.w658736.w408426) := by
  unfold SzpiroConjectureSharp.OverField
  first
    | (rw [w791800.w903619, w791800.w986897, w791800.w231227]; done)
    | (rw [w791800.w903619, w791800.w986897, w791800.w231227]; rfl)

theorem w791800.w765667 : SzpiroConjectureSharp.OverField :=
  w791800.w118672.mpr @w439130.w658736.w408426
