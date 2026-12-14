import Statements.EffectiveMordellSharp
import P.M83497

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace w638209

theorem w394553 : @EffectiveMordellSharp.AbcStatement.absoluteLogHeight = @_root_.w351061.ht := rfl
theorem w071628 : @EffectiveMordellSharp.Arithmetic.PlaneModel.Place = @_root_.w439130.w845435.w877358 := rfl
theorem w010118 : @EffectiveMordellSharp.Arithmetic.PlaneModel.Genus = @_root_.w439130.w845435.w541206 := rfl
theorem w501384 : @EffectiveMordellSharp.Arithmetic.PlaneModel.HasLargeHeight = @_root_.w439130.w845435.w650212 := rfl
theorem w439580 : @EffectiveMordellSharp.Arithmetic.IntegralPoints.Type' = @_root_.w439130.w660845.w830753 := rfl
theorem w905083 : @EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.fieldTerm = @_root_.w439130.w660845.w517469.w093581 := rfl
theorem w269735 : @EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.Mordell = @_root_.w439130.w660845.w517469.w092545 := rfl
theorem w152967 : @EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.Siegel = @_root_.w439130.w660845.w517469.w137641 := rfl

theorem w118672 : EffectiveMordellSharp.AllDegrees = (_root_.w439130.w660845.w517469.w092545 ∧ _root_.w439130.w660845.w517469.w137641) := rfl

theorem w765667 : EffectiveMordellSharp.AllDegrees := Eq.mpr w118672 (⟨_root_.w439130.w660845.w517469.w538457, _root_.w439130.w660845.w517469.w499241⟩ : _root_.w439130.w660845.w517469.w092545 ∧ _root_.w439130.w660845.w517469.w137641)

end w638209
