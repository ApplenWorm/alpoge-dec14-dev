module
public import P.M19468
public import P.M26652

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real
open scoped MatrixGroups Manifold

private lemma w770871 : MDiff w949631 :=
  ((ModularFormClass.holo ModularForm.E₄).pow 3).div
    (ModularFormClass.holo CuspForm.discriminant) ModularForm.discriminant_ne_zero

theorem w725955 :
    ∃ a : ℕ → ℤ, a 0 = 1 ∧ w935909 1 1 w949631 (fun k => (a k : ℂ)) := by
  obtain ⟨c, hc0, -, hc⟩ := ModularForm.w054570
  refine ⟨c, hc0, w770871, fun τ => ?_⟩
  simpa [w949631, ModularForm.w695924] using hc τ

end w387988
