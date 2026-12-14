module
public import P.M25666
public import P.M49194

@[expose] public section

namespace w387988

open Matrix

theorem w253973 : w198060 := by
  intro p _ μ M M' hp hμ h
  exact w199231 μ (hμ.trans (by rw [ZMod.card]; omega)) M M' fun a =>
    (h a).imp fun U ⟨hU, w639430⟩ => ⟨hU, by rw [w639430, Matrix.mulVec_mulVec]⟩

end w387988
