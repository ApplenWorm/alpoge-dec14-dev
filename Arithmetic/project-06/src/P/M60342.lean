import P.M44110

namespace w439130.E.v208099.w727035.w400738
open w439130.E w439130.E.v208099

theorem w715561 : w400738 := by
  intro A d n S σ _ _ a
  refine ⟨fun P hP E g hU => (S.w870895 P hP).w163620 E a g hU, fun P hP E g hU => ?_⟩
  obtain ⟨κ₁, l, hz⟩ := (S.exact P hP).zeta
  exact hz.w163620 E a g hU

theorem w549452 : w953010 := fun _ _ => w715561

end w439130.E.v208099.w727035.w400738
