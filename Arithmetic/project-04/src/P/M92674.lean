module
public import P.M25666

@[expose] public section

namespace w387988

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem w340991 (g : SL(2, ℤ)) (τ : ℍ) : w949631 (g • τ) = w949631 τ := by
  have hg : (g : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨g, rfl⟩
  have hE : ModularForm.E₄ (g • τ) = denom g τ ^ (4 : ℤ) * ModularForm.E₄ τ :=
    SlashInvariantForm.slash_action_eqn'' ModularForm.E₄ hg τ
  have hΔ : ModularForm.discriminant (g • τ) = denom g τ ^ (12 : ℤ) * ModularForm.discriminant τ :=
    SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant hg τ
  have hd : denom g τ ≠ 0 := denom_ne_zero g τ
  have h0 : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  simp only [w949631, hE, hΔ]
  field_simp

end w387988
