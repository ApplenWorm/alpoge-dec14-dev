module

public import P.M15832

@[expose] public section

open UpperHalfPlane

open scoped MatrixGroups

noncomputable section

namespace ModularForm

theorem w280800 (γ : SL(2, ℤ)) (τ : ℍ) : w695924 (γ • τ) = w695924 τ := by
  have hγ : (Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ, rfl⟩
  have hE : E₄ (γ • τ) =
      denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ (4 : ℤ) * E₄ τ :=
    SlashInvariantForm.slash_action_eqn'' E₄ hγ τ
  have hD : discriminant (γ • τ) =
      denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ (12 : ℤ) * discriminant τ :=
    SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant hγ τ
  have hd : denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ≠ 0 := denom_ne_zero _ _
  rw [w695924, w695924, hE, hD]
  have h12 : denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ (12 : ℤ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ (4 : ℤ)) ^ 3 := by
    rw [← zpow_natCast, ← zpow_mul]; norm_num
  rw [h12, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ (zpow_ne_zero _ hd))]

end ModularForm
