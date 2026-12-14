import Mathlib
import P.M62824
import P.M13907
import P.M54329

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace w733392.C.w575666

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {w131897 : Type} [Field w131897] [DecidableEq w131897]

def w260479 (e w r : w131897) : w131897 := (2 * (1 + e * r) * (r + 1) + 4 * w * r) / (1 - e * r) ^ 2

def w687699 {l : w131897} (T : (w651222 l).toAffine.Point) (j : ℕ) : w131897 := w972207 T * (w972207 (j • T))⁻¹

theorem w973001 {l : w131897} (T : (w651222 l).toAffine.Point) : w687699 T 0 = 0 := by
  simp [w687699, w213485.w058541]

theorem w567117 {l : w131897} (T : (w651222 l).toAffine.Point) (h : w972207 T ≠ 0) : w687699 T 1 = 1 := by
  simp [w687699, h]

theorem w795128 {l : w131897} (T : (w651222 l).toAffine.Point) (j : ℕ) (h : j • T = 0) :
    w687699 T j = 0 := by
  simp [w687699, h, w213485.w058541]

theorem w401840 [CharZero w131897] (l : w131897) (hl : l ≠ 0) (w239942 : l ≠ 1) (S T : (w651222 l).toAffine.Point)
    (hT : T ≠ 0) (w254762 : w972207 T ≠ 0) (hS : S ≠ 0 → w972207 S ≠ 0) (w713276 : w972207 S * w972207 T ≠ l) :
    (S + T ≠ 0 → w972207 (S + T) ≠ 0) ∧
      w972207 T * (w972207 (S + T))⁻¹ + w972207 T * (w972207 (S - T))⁻¹ =
        w260479 (l * (w972207 T)⁻¹ ^ 2) (v150566 l * (w972207 T)⁻¹) (w972207 T * (w972207 S)⁻¹) := by
  by_cases hS0 : S = 0
  · subst hS0
    simp only [zero_add, zero_sub, w213485.w025846, w213485.w058541, inv_zero, mul_zero]
    refine ⟨fun _ => w254762, ?_⟩
    rw [mul_inv_cancel₀ w254762]
    unfold w260479
    norm_num
  · have hxS := hS hS0
    obtain ⟨h1, -, hp⟩ := w446739 w131897 l hl w239942 S T hS0 hT w713276
    refine ⟨h1, ?_⟩
    have hne' : w972207 S * w972207 T - l ≠ 0 := sub_ne_zero.mpr w713276
    have hc : (w972207 S * w972207 T - l) ^ 2 ≠ 0 := pow_ne_zero 2 hne'
    have hsum : (w972207 S * w972207 T - l) ^ 2 * ((w972207 (S + T))⁻¹ + (w972207 (S - T))⁻¹) =
        2 * (w972207 S + w972207 T) * (w972207 S * w972207 T + l) + 4 * v150566 l * w972207 S * w972207 T := by
      have h := congrArg (fun p => Polynomial.coeff p 1) hp
      rw [w213485.w098123] at h
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X_one, Polynomial.coeff_C] at h
      norm_num at h
      first | linear_combination h | linear_combination -h
    have hr : (w972207 (S + T))⁻¹ + (w972207 (S - T))⁻¹ =
        (2 * (w972207 S + w972207 T) * (w972207 S * w972207 T + l) + 4 * v150566 l * w972207 S * w972207 T) /
          (w972207 S * w972207 T - l) ^ 2 := by
      rw [eq_div_iff hc]; linear_combination hsum
    rw [← mul_add, hr]
    have key : 1 - l * (w972207 T)⁻¹ ^ 2 * (w972207 T * (w972207 S)⁻¹) = (w972207 S * w972207 T - l) / (w972207 S * w972207 T) := by
      field_simp
      try ring
    unfold w260479
    rw [key]
    field_simp
    try ring

end

end w733392.C.w575666
