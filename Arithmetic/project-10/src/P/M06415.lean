module
public import P.M18996

@[expose] public section

namespace w387988

open w351061 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem w035867 {N p : ℕ} [NeZero p] (g : ℍ → ℂ)
    (hg : ∀ γ ∈ Gamma0 (p * N), g ∣[(2 : ℤ)] γ = g) {δ : SL(2, ℤ)} (w697374 : (p : ℤ) ∣ δ 0 1)
    (w692944 : (N : ℤ) ∣ δ 1 0) :
    (g ∣[(2 : ℤ)] w970226 p) ∣[(2 : ℤ)] δ = g ∣[(2 : ℤ)] w970226 p := by
  obtain ⟨b, hb⟩ := w697374
  obtain ⟨c, hc⟩ := w692944
  have w557112 := δ.det_coe
  rw [Matrix.det_fin_two, hb, hc] at w557112
  obtain ⟨δ', w783849, w254759, w754179, w206190⟩ : ∃ δ' : SL(2, ℤ), δ' 0 0 = δ 0 0 ∧ δ' 0 1 = b ∧
      δ' 1 0 = p * N * c ∧ δ' 1 1 = δ 1 1 :=
    ⟨⟨!![δ 0 0, b; p * N * c, δ 1 1], by rw [Matrix.det_fin_two_of]; linear_combination w557112⟩,
      rfl, rfl, rfl, rfl⟩
  have hmem : δ' ∈ Gamma0 (p * N) := by
    rw [Gamma0_mem, w754179]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨c, by push_cast; ring⟩
  have w841431 : w970226 p * (δ : GL (Fin 2) ℝ) = (δ' : GL (Fin 2) ℝ) * w970226 p := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [w711882, Matrix.mul_apply, Fin.sum_univ_two, hb, hc, w783849, w254759, w754179, w206190,
        Matrix.SpecialLinearGroup.map_apply_coe,
        RingHom.mapMatrix_apply, Matrix.map_apply] <;> ring
  rw [ModularForm.SL_slash, ← SlashAction.slash_mul, w841431, SlashAction.slash_mul,
    ← ModularForm.SL_slash, hg δ' hmem]

end w387988
