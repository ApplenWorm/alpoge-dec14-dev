module
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

@[expose] public section

namespace w387988

open Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

theorem w425366 {k : ℤ} {M p : ℕ} {f : ℍ → ℂ} {D A : GL (Fin 2) ℝ}
    (β : SL(2, ℤ)) (j : ℕ)
    (hD : (D : Matrix (Fin 2) (Fin 2) ℝ) = !![(p : ℝ), 0; 0, 1])
    (hA : (A : Matrix (Fin 2) (Fin 2) ℝ) = !![1, (j : ℝ); 0, (p : ℝ)])
    (hβ₀ : β 0 0 = 1) (hβ₁ : β 1 0 = -M) (w746267 : (p : ℤ) ∣ β 1 1)
    (hf : ∀ γ ∈ Gamma0 M, f ∣[k] γ = f) :
    (f ∣[k] D) ∣[k] (β * ModularGroup.T ^ j) = f ∣[k] A := by
  obtain ⟨y, hy⟩ := w746267
  have w557112 : (p : ℤ) * y + M * β 0 1 = 1 := by
    have h := Matrix.SpecialLinearGroup.det_coe β
    rw [Matrix.det_fin_two, hβ₀, hβ₁, hy] at h
    linear_combination h
  obtain ⟨γ, hγ⟩ : ∃ γ : SL(2, ℤ),
      (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![(p : ℤ), β 0 1; -(M : ℤ), y] := by
    refine ⟨⟨!![(p : ℤ), β 0 1; -(M : ℤ), y], ?_⟩, rfl⟩
    rw [Matrix.det_fin_two_of]
    linear_combination w557112
  have hmem : γ ∈ Gamma0 M := Gamma0_mem.mpr (by simp [hγ])
  have hT : ((ModularGroup.T ^ j : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, (j : ℤ); 0, 1] := by
    rw [← zpow_natCast]
    exact ModularGroup.coe_T_zpow j
  have w618193 : ((β * ModularGroup.T ^ j : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, j + β 0 1; -(M : ℤ), -(M * j) + p * y] := by
    rw [Matrix.SpecialLinearGroup.coe_mul, hT, Matrix.eta_fin_two (β : Matrix (Fin 2) (Fin 2) ℤ)]
    ext i l
    fin_cases i <;> fin_cases l <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hβ₀, hβ₁, hy]
  generalize β * ModularGroup.T ^ j = g at w618193 ⊢
  have hmul : D * (g : GL (Fin 2) ℝ) = (γ : GL (Fin 2) ℝ) * A := by
    ext i l
    fin_cases i <;> fin_cases l <;>
      simp [hD, hA, hγ, w618193, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [ModularForm.SL_slash, ← SlashAction.slash_mul, hmul, SlashAction.slash_mul,
    ← ModularForm.SL_slash, hf γ hmem]

end w387988
