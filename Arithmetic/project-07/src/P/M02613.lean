module
public import P.M25666
public import P.M26652

@[expose] public section

namespace w387988

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem w543800 : w066765 := by
  obtain ⟨c, hc0, -, hc⟩ := ModularForm.w054570
  refine ⟨c, hc0, ?_, fun τ => ?_⟩
  · exact ((ModularFormClass.holo ModularForm.E₄).pow 3).div CuspForm.discriminant.holo'
      ModularForm.discriminant_ne_zero
  · simpa [pow_one, w949631, ModularForm.w695924] using hc τ

end w387988
