module
public import P.M18996
public import P.M53293

@[expose] public section

namespace w387988

open w351061 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem w559777 {M p : ℕ} [NeZero p] (hp : p.Prime)
    (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (hf : w669086 f a)
    (hT : (⇑f ∣[(2 : ℤ)] w970226 p) ∣[(2 : ℤ)] ModularGroup.T = ⇑f ∣[(2 : ℤ)] w970226 p) :
    a 1 = 0 := by
  have hpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have w357838 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have w557112 : (w970226 p).det.val = p := by
    simp [Matrix.GeneralLinearGroup.val_det_apply, w711882, Matrix.det_fin_two]
  have w239453 : ∀ z : ℍ, ((w970226 p • z : ℍ) : ℂ) = (z : ℂ) / p := fun z ↦ by
    rw [coe_smul_of_det_pos (w557112 ▸ hpos)]
    simp [num, denom, w711882]
  have w267011 : ∀ z : ℍ,
      (⇑f ∣[(2 : ℤ)] w970226 p) z = f (w970226 p • z) * (p : ℂ)⁻¹ := fun z ↦ by
    rw [ModularForm.slash_apply, w557112]
    simp [σ, w557112, hpos, denom, w711882]
    field_simp
  have hvadd : ∀ τ : ℍ, f ((((1 : ℤ) : ℝ) / p) +ᵥ τ) = f τ := fun τ ↦ by
    let w : ℍ := ⟨(p : ℂ) * τ, by simpa [hpos] using τ.im_pos⟩
    have e1 : w970226 p • w = τ := by
      ext
      rw [w239453]
      simp [w]
      field_simp
    have e2 : w970226 p • ((1 : ℝ) +ᵥ w) = (((1 : ℤ) : ℝ) / p) +ᵥ τ := by
      ext
      rw [w239453, coe_vadd, coe_vadd]
      simp [w]
      field_simp
    have w958299 : denom (ModularGroup.T : GL (Fin 2) ℝ) (w : ℂ) = 1 := by
      rw [ModularGroup.denom_apply]
      simp [ModularGroup.coe_T]
    have h1 := congrFun hT w
    rw [ModularForm.SL_slash_apply, w267011, w267011, modular_T_smul, e1, e2] at h1
    rw [w958299, one_zpow, mul_one] at h1
    exact mul_right_cancel₀ (inv_ne_zero w357838) (by simpa using h1)
  have h₁ := w229622 hp f 1 (by exact_mod_cast hp.not_dvd_one) hvadd
  rw [hf 1] at h₁
  exact_mod_cast h₁

end w387988
