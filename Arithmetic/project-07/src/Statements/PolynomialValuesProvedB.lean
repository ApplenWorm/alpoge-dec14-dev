import Statements.PolynomialValues
import P.M06320

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace w338165

theorem w394553 : @PolynomialValues.Arithmetic.Deduction.SectorPacking.SectorPacking = @_root_.w439130.v648205.w519749.w519749 := rfl
theorem w071628 : @PolynomialValues.Arithmetic.Deduction.AnySector.sector = @_root_.w439130.v648205.w540248.w337433 := rfl
theorem w010118 : @PolynomialValues.Arithmetic.Deduction.AnySector.DegreeTwo = @_root_.w439130.v648205.w540248.w857601 := rfl

theorem w118672 : PolynomialValues.Sectors = (_root_.w439130.v648205.w540248.w857601 ∧ _root_.w439130.v648205.w519749.w519749) := rfl

theorem w765667 : PolynomialValues.Sectors := Eq.mpr w118672 (⟨_root_.w439130.v648205.w540248.w303375, _root_.w439130.v648205.w519749.w849908⟩ : _root_.w439130.v648205.w540248.w857601 ∧ _root_.w439130.v648205.w519749.w519749)

end w338165
