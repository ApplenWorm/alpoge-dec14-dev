module
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

@[expose] public section

namespace w387988

open Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

theorem w134324 {k : ℤ} {M p : ℕ} {f : ℍ → ℂ} {D : GL (Fin 2) ℝ}
    (hD : (D : Matrix (Fin 2) (Fin 2) ℝ) = !![(p : ℝ), 0; 0, 1])
    (hf : ∀ γ ∈ Gamma0 M, f ∣[k] γ = f) :
    ∀ γ ∈ Gamma0 (p * M), (f ∣[k] D) ∣[k] γ = f ∣[k] D := by
  intro γ hγ
  obtain ⟨c, hc⟩ : ((p * M : ℕ) : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
  push_cast at hc
  obtain ⟨γ', hγ'⟩ : ∃ γ' : SL(2, ℤ),
      (γ' : Matrix (Fin 2) (Fin 2) ℤ) = !![γ 0 0, p * γ 0 1; M * c, γ 1 1] := by
    refine ⟨⟨!![γ 0 0, p * γ 0 1; M * c, γ 1 1], ?_⟩, rfl⟩
    have h := Matrix.SpecialLinearGroup.det_coe γ
    rw [Matrix.det_fin_two] at h
    rw [Matrix.det_fin_two_of]
    linear_combination h + γ 0 1 * hc
  have hmem : γ' ∈ Gamma0 M := Gamma0_mem.mpr (by simp [hγ'])
  have hmul : D * (γ : GL (Fin 2) ℝ) = (γ' : GL (Fin 2) ℝ) * D := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hD, hγ', Matrix.mul_apply, Fin.sum_univ_two, hc] <;> ring
  rw [ModularForm.SL_slash, ← SlashAction.slash_mul, hmul, SlashAction.slash_mul,
    ← ModularForm.SL_slash, hf γ' hmem]

end w387988
