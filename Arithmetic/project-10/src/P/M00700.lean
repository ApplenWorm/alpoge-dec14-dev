module
public import P.M26446

@[expose] public section

namespace w387988

open Real UpperHalfPlane

theorem w225651 (M : ℕ) (τ : ℍ) :
    ((w851535 M • τ : ℍ) : ℂ) = τ / ((M : ℂ) * τ + 1) := by
  rw [coe_specialLinearGroup_apply]
  simp [w851535]

theorem w432931 (M : ℕ) (τ : ℍ) : (M : ℝ) * τ.im ≤ ‖(M : ℂ) * τ + 1‖ := by
  have h := Complex.abs_im_le_norm ((M : ℂ) * τ + 1)
  have w588651 : ((M : ℂ) * τ + 1).im = (M : ℝ) * τ.im := by simp
  rw [w588651, abs_of_nonneg (by positivity)] at h
  exact h

private theorem w677887 (M : ℕ) (τ : ℍ) :
    (w851535 M • τ : ℍ).im = τ.im / Complex.normSq ((M : ℂ) * τ + 1) := by
  rw [← UpperHalfPlane.coe_im, w225651, Complex.div_im]
  have w795422 : ((M : ℂ) * τ + 1).re = (M : ℝ) * τ.re + 1 := by simp
  have w588651 : ((M : ℂ) * τ + 1).im = (M : ℝ) * τ.im := by simp
  rw [w795422, w588651, UpperHalfPlane.coe_im, UpperHalfPlane.coe_re]
  field_simp
  ring

theorem w856703 (M : ℕ) (hM : 1 ≤ M) (τ : ℍ)
    (h : |(M : ℝ) * τ.re + 1| ≤ M * τ.im) :
    1 / (2 * (M : ℝ) ^ 2 * τ.im) ≤ (w851535 M • τ : ℍ).im := by
  have hy : 0 < τ.im := τ.im_pos
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN : Complex.normSq ((M : ℂ) * τ + 1) = ((M : ℝ) * τ.re + 1) ^ 2 + ((M : ℝ) * τ.im) ^ 2 := by
    rw [Complex.normSq_apply]
    simp
    ring
  have hsq : ((M : ℝ) * τ.re + 1) ^ 2 ≤ ((M : ℝ) * τ.im) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hpos : 0 < Complex.normSq ((M : ℂ) * τ + 1) := by
    rw [hN]
    have : 0 < ((M : ℝ) * τ.im) ^ 2 := by positivity
    positivity
  rw [w677887, div_le_div_iff₀ (by positivity) hpos, hN]
  nlinarith

end w387988
