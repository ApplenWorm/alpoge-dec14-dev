module
public import P.M85453

@[expose] public section

namespace w439130.w611278.v276569

theorem w753037 : w178434 := by
  intro k S K L _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  exact ⟨IsNoetherianRing.of_finite S _, integralClosure.isIntegrallyClosedOfFiniteExtension K,
    integralClosure.isFractionRing_of_finite_extension K L⟩

end w439130.w611278.v276569
