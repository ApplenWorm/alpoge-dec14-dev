module

public import P.M02609
public import P.M85468
public import P.M74067

@[expose] public section

namespace w883580.w129986

theorem w585272 (hH : w073428) (w051453 : RiemannHypothesis) :
    w001138 := by
  intro N _ χ s h0 h1 hz
  have hs1 : s ≠ 1 := by
    rintro rfl
    simp at h1
  have hz' : χ.primitiveCharacter.LFunction s = 0 :=
    w182686 χ h0 hs1 hz
  by_cases hc : χ.conductor = 1
  · have w313712 : χ.primitiveCharacter = 1 := DirichletCharacter.level_one' _ hc
    rw [w313712] at hz'
    exact w956606 w051453 χ.conductor h0 h1 hz'
  · exact w928421 hH (DirichletCharacter.primitiveCharacter_isPrimitive χ) hc
      h0 h1 hz'

end w883580.w129986
