import Statements.EffectiveMordellSharp
import P.M87023

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace w281325

theorem w394553 : @EffectiveMordellSharp.AbcStatement.absoluteLogHeight = @_root_.w351061.ht := rfl
theorem w071628 : @EffectiveMordellSharp.Arithmetic.D.Smooth = @_root_.w439130.D.v374654 := rfl
theorem w010118 : @EffectiveMordellSharp.Arithmetic.D.SuperellipticCondition = @_root_.w439130.D.w732003 := rfl
theorem w501384 : @EffectiveMordellSharp.Arithmetic.D.hP = @_root_.w439130.D.v088786 := rfl
theorem w439580 : @EffectiveMordellSharp.Arithmetic.D.hU = @_root_.w439130.D.v074802 := rfl
theorem w905083 : @EffectiveMordellSharp.Arithmetic.CurveHeights.Superelliptic = @_root_.w439130.w180618.w443143 := rfl
theorem w269735 : @EffectiveMordellSharp.Arithmetic.CurveHeights.SmoothPlane = @_root_.w439130.w180618.w906751 := rfl

theorem w118672 : EffectiveMordellSharp.Special = (_root_.w439130.w180618.w906751 ∧ _root_.w439130.w180618.w443143) := rfl

theorem w765667 : EffectiveMordellSharp.Special := Eq.mpr w118672 (⟨_root_.w439130.w180618.w205797, _root_.w439130.w180618.w604577⟩ : _root_.w439130.w180618.w906751 ∧ _root_.w439130.w180618.w443143)

end w281325
