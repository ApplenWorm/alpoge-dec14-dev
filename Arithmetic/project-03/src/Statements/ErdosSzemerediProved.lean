import Statements.ErdosSzemeredi
import P.M05309

set_option smartUnfolding false in
theorem w574923.w685450 :
    @ErdosSzemeredi.Corollaries.SumProduct.sums = @_root_.w387988.w898504.w903181 ∧
    @ErdosSzemeredi.Corollaries.SumProduct.prods = @_root_.w387988.w898504.v347419 ∧
    @ErdosSzemeredi.AbcStatement.tower = @_root_.w351061.w719260 ∧
    @ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.SumProductWith = @_root_.w387988.w898504.w363232.w227842 ∧
    @ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ThreeSets = @_root_.w387988.w898504.w363232.w159041 ∧
    @ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ManyFoldWith = @_root_.w387988.w898504.w363232.w496674 ∧
    @ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ManyTerms = @_root_.w387988.w898504.w363232.w906684 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option smartUnfolding false in
theorem w574923.w118672 : ErdosSzemeredi.Statement = 
    ((type_of% @w387988.w898504.w363232.w097985) ∧ (type_of% @w387988.w898504.w363232.w165977)) :=
  rfl

theorem w574923.w765667 : ErdosSzemeredi.Statement :=
  w574923.w118672.mpr ⟨w387988.w898504.w363232.w097985, w387988.w898504.w363232.w165977⟩
