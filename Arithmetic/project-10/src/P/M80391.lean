module
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

@[expose] public section

namespace w387988

open CongruenceSubgroup
open scoped MatrixGroups

theorem w177516 {M : ℕ} {γ σ : SL(2, ℤ)} {g u : ℤ}
    (hu : IsCoprime u M) (h₀ : g * γ 1 0 ≡ u * σ⁻¹ 1 0 [ZMOD M])
    (h₁ : g * γ 1 1 ≡ u * σ⁻¹ 1 1 [ZMOD M]) :
    γ * σ ∈ Gamma0 M := by
  have w557112 : σ 0 0 * σ 1 1 - σ 0 1 * σ 1 0 = 1 := by
    have h := σ.det_coe
    rwa [Matrix.det_fin_two] at h
  have hi₀ : σ⁻¹ 1 0 = -σ 1 0 := by
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  have hi₁ : σ⁻¹ 1 1 = σ 0 0 := by
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  rw [hi₀] at h₀
  rw [hi₁] at h₁
  obtain ⟨k₀, hk₀⟩ := h₀.dvd
  obtain ⟨k₁, hk₁⟩ := h₁.dvd
  obtain ⟨α, β, hαβ⟩ := hu
  have hg : IsCoprime g M :=
    ⟨α * (σ 1 1 * γ 1 1 + σ 0 1 * γ 1 0), α * (σ 1 1 * k₁ + σ 0 1 * k₀) + β, by
      linear_combination hαβ + α * u * w557112 - α * σ 1 1 * hk₁ - α * σ 0 1 * hk₀⟩
  have hdvd : (M : ℤ) ∣ g * (γ * σ) 1 0 :=
    ⟨-(σ 0 0 * k₀ + σ 1 0 * k₁), by
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination -σ 0 0 * hk₀ - σ 1 0 * hk₁⟩
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact hg.symm.dvd_of_dvd_mul_left hdvd

end w387988
