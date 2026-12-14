module
public import P.M04352
public import Mathlib.FieldTheory.Galois.Infinite

public section

namespace w387988.w875162.w445806

private theorem w843990 : IsGalois ℚ v864631 :=
  isGalois_iff.mpr ⟨IsAlgClosure.separable ℚ v864631, IsAlgClosure.normal ℚ v864631⟩

theorem w451572 : w876563 := by
  intro L x hx
  have := w843990
  rw [← InfiniteGalois.fixedField_fixingSubgroup L]
  exact (IntermediateField.mem_fixedField_iff _ _).mpr hx

end w387988.w875162.w445806
