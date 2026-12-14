module
public import P.M25666

@[expose] public section

namespace w387988

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private lemma w595627 {a₁ b₁ a₂ b₂ : ℂ} (h₁ : a₁ ^ 3 - b₁ ^ 2 ≠ 0)
    (h₂ : a₂ ^ 3 - b₂ ^ 2 ≠ 0) (h : a₁ ^ 3 / (a₁ ^ 3 - b₁ ^ 2) = a₂ ^ 3 / (a₂ ^ 3 - b₂ ^ 2)) :
    ∃ μ : ℂ, μ ≠ 0 ∧ a₂ = μ ^ 4 * a₁ ∧ b₂ = μ ^ 6 * b₁ := by
  have key : a₁ ^ 3 * b₂ ^ 2 = a₂ ^ 3 * b₁ ^ 2 := by
    rw [div_eq_div_iff h₁ h₂] at h
    linear_combination -h
  by_cases ha₁ : a₁ = 0
  · subst ha₁
    have hb₁ : b₁ ≠ 0 := by rintro rfl; simp at h₁
    have ha₂ : a₂ = 0 := by
      have : a₂ ^ 3 * b₁ ^ 2 = 0 := by rw [← key]; ring
      simpa [hb₁] using this
    subst ha₂
    have hb₂ : b₂ ≠ 0 := by rintro rfl; simp at h₂
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (b₂ / b₁) (by norm_num : 0 < 6)
    refine ⟨μ, ?_, by ring, ?_⟩
    · rintro rfl
      exact hb₂ (by simpa [hb₁, eq_comm] using hμ)
    · rw [hμ]; field_simp
  by_cases hb₁ : b₁ = 0
  · subst hb₁
    have hb₂ : b₂ = 0 := by
      have : a₁ ^ 3 * b₂ ^ 2 = 0 := by rw [key]; ring
      simpa [ha₁] using this
    subst hb₂
    have ha₂ : a₂ ≠ 0 := by rintro rfl; simp at h₂
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (a₂ / a₁) (by norm_num : 0 < 4)
    refine ⟨μ, ?_, ?_, by ring⟩
    · rintro rfl
      exact ha₂ (by simpa [ha₁, eq_comm] using hμ)
    · rw [hμ]; field_simp
  have ha₂ : a₂ ≠ 0 := by
    rintro rfl
    apply hb₁
    have : a₁ ^ 3 * b₂ ^ 2 = 0 := by rw [key]; ring
    have hb₂ : b₂ = 0 := by simpa [ha₁] using this
    subst hb₂; simp at h₂
  have hb₂ : b₂ ≠ 0 := by
    rintro rfl
    have : a₂ ^ 3 * b₁ ^ 2 = 0 := by rw [← key]; ring
    simp [ha₂, hb₁] at this
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (b₂ * a₁ / (b₁ * a₂)) (by norm_num : 0 < 2)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    have : b₂ * a₁ / (b₁ * a₂) = 0 := by simpa [eq_comm] using hμ
    simp [ha₁, ha₂, hb₁, hb₂] at this
  have h4 : μ ^ 4 = a₂ / a₁ := by
    rw [show μ ^ 4 = (μ ^ 2) ^ 2 by ring, hμ]
    field_simp
    linear_combination key
  refine ⟨μ, hμ0, ?_, ?_⟩
  · rw [h4]; field_simp
  · rw [show μ ^ 6 = μ ^ 2 * μ ^ 4 by ring, hμ, h4]
    field_simp

theorem w382383 {τ₁ τ₂ : ℍ} (h : w949631 τ₁ = w949631 τ₂) :
    ∃ μ : ℂ, μ ≠ 0 ∧ ModularForm.E₄ τ₂ = μ ^ 4 * ModularForm.E₄ τ₁ ∧
      ModularForm.E₆ τ₂ = μ ^ 6 * ModularForm.E₆ τ₁ := by
  have hΔ (τ : ℍ) : ModularForm.E₄ τ ^ 3 - ModularForm.E₆ τ ^ 2 ≠ 0 := by
    intro h0
    apply ModularForm.discriminant_ne_zero τ
    rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq, h0, zero_div]
  have hj (τ : ℍ) : w949631 τ = 1728 * (ModularForm.E₄ τ ^ 3 /
      (ModularForm.E₄ τ ^ 3 - ModularForm.E₆ τ ^ 2)) := by
    rw [w949631, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq, div_div_eq_mul_div]
    ring
  rw [hj, hj] at h
  exact w595627 (hΔ τ₁) (hΔ τ₂) (mul_left_cancel₀ (by norm_num) h)

end w387988
