module
public import P.M87500
public import P.M37687

@[expose] public section

namespace w387988

open Real UpperHalfPlane

theorem w568975 : w123001 := by
  intro τ μ L hμ h₁ h₂
  have hL : L = w516882.v973028.w322484 τ μ hμ := by
    obtain ⟨ω₁, ω₂, h⟩ := L
    simp only at h₁ h₂
    subst h₁ h₂
    simp only [w516882.v973028.w322484, PeriodPair.mk.injEq, and_true]
    ring
  subst hL
  exact ⟨w516882.v973028.w617696 τ μ hμ,
    w516882.v973028.w402144 τ μ hμ⟩

end w387988
