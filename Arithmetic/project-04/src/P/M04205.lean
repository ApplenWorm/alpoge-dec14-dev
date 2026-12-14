module
public import P.M35214
public import P.M84541

@[expose] public section

namespace w387988

open UpperHalfPlane

theorem w107685 {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : w266749 W L) {τ : ℍ} {μ : ℂ} (hμ : μ ≠ 0)
    (h : L.lattice = (w508455 τ μ hμ).lattice) : W.c₄ ^ 3 / W.Δ = w949631 τ := by
  obtain ⟨h₂, h₃⟩ := hL
  have hP : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  have hD : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  have hg₂ : L.g₂ = (w508455 τ μ hμ).g₂ := by
    rw [PeriodPair.g₂, PeriodPair.g₂, w716625 h]
  have hg₃ : L.g₃ = (w508455 τ μ hμ).g₃ := by
    rw [PeriodPair.g₃, PeriodPair.g₃, w716625 h]
  have hc₄ : W.c₄ = (2 * (Real.pi : ℂ)) ^ 4 * ModularForm.E₄ τ / μ ^ 4 := by
    have := h₂.symm.trans (hg₂.trans (w080046 τ μ hμ))
    field_simp at this ⊢
    linear_combination this
  have w857313 : W.c₆ = (2 * (Real.pi : ℂ)) ^ 6 * ModularForm.E₆ τ / μ ^ 6 := by
    have := h₃.symm.trans (hg₃.trans (w311070 τ μ hμ))
    field_simp at this ⊢
    linear_combination this
  have hΔ : W.Δ = (2 * (Real.pi : ℂ)) ^ 12 * ModularForm.discriminant τ / μ ^ 12 := by
    apply mul_left_cancel₀ (by norm_num : (1728 : ℂ) ≠ 0)
    rw [W.c_relation, hc₄, w857313, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
    field_simp
  rw [w949631, hc₄, hΔ]
  field_simp

end w387988
