module
public import P.M84541
public import P.M15992
public import P.M73913
public import P.M78006

@[expose] public section

namespace w387988

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem w972590 {τ₁ τ₂ : ℍ} (h : w949631 τ₁ = w949631 τ₂) :
    ∃ g : SL(2, ℤ), g • τ₁ = τ₂ := by
  obtain ⟨μ, hμ, h₄, h₆⟩ := w382383 h
  have hν : μ⁻¹ ≠ 0 := inv_ne_zero hμ
  refine w783374 hν (w006740 ?_ ?_)
  · rw [w080046, w080046, h₄]
    field_simp
  · rw [w311070, w311070, h₆]
    field_simp

end w387988
