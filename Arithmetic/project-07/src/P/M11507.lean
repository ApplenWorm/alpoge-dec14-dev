module
public import P.M09011
public import P.M94054
public import P.M84649
public import P.M55444
public import P.M94530
public import P.M55744

@[expose] public section

namespace w387988

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem w155931 : w579688 := by
  intro τ
  split_ifs with h₀ h₁
  · obtain ⟨g, hg⟩ := (w202222.2 UpperHalfPlane.ρ τ).1 (w002640.trans h₀.symm)
    subst hg
    rw [w315707, w980011]
  · obtain ⟨g, hg⟩ := (w202222.2 UpperHalfPlane.I τ).1 (w308344.trans h₁.symm)
    subst hg
    rw [w315707, w027466]
  · exact w706861 h₀ h₁

end w387988
