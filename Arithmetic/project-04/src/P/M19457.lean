module
public import P.M22421
import P.M53852
import P.M00703

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

theorem w637665 {T : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : ∀ v, T.mulVec v = v ∨ T.mulVec v = -v) : T = 1 ∨ T = -1 := by
  have w931234 : T 1 0 = 0 := by
    rcases h ![1, 0] with h0 | h0 <;>
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h0 1
  have w704676 : T 0 1 = 0 := by
    rcases h ![0, 1] with h1 | h1 <;>
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h1 0
  rcases h ![1, 1] with h2 | h2
  · left
    have a := congrFun h2 0
    have b := congrFun h2 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, w931234, w704676] at a b
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, w931234, w704676]
  · right
    have a := congrFun h2 0
    have b := congrFun h2 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, w931234, w704676] at a b
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, w931234, w704676]

theorem w317549.w355252 {σ : ℂ ≃+* ℂ} {τ₁ τ₂ : ℍ} {S S' : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hj : w949631 τ₂ ≠ 0 ∧ w949631 τ₂ ≠ 1728) (hS : w317549 σ τ₁ τ₂ S)
    (hS' : w317549 σ τ₁ τ₂ S') (hd : S.det ≠ 0) (hd' : S'.det ≠ 0) : S' = S ∨ S' = -S := by
  have hΔ : w062041 τ₂ ≠ 0 := w009831 w532041 τ₂
  have w513829 : w383786 τ₂ = w949631 τ₂ := w793698.2.2.2.1 τ₂
  have hc₄ : w235363 τ₂ ≠ 0 := by
    intro h
    apply hj.1
    rw [← w513829, w383786, h]
    simp
  have w857313 : w325411 τ₂ ≠ 0 := by
    intro h
    apply hj.2
    rw [← w513829, w383786, div_eq_iff hΔ, w062041, h]
    ring
  have hx : ∀ v, w102959 p (S'.mulVec v) τ₂ = w102959 p (S.mulVec v) τ₂ := by
    intro v
    have h := (hS' 0 v).symm.trans (hS 0 v)
    simp only [w709496] at h
    rw [div_left_inj' hΔ] at h
    exact mul_left_cancel₀ (mul_ne_zero hc₄ w857313) h
  have w527694 : ∀ v, S'.mulVec v = S.mulVec v ∨ S'.mulVec v = -S.mulVec v := by
    intro v
    by_cases w573381 : v = 0
    · subst w573381
      simp
    have ha : S'.mulVec v ≠ 0 := fun h => w573381 (Matrix.eq_zero_of_mulVec_eq_zero hd' h)
    have hb : S.mulVec v ≠ 0 := fun h => w573381 (Matrix.eq_zero_of_mulVec_eq_zero hd h)
    by_contra hc
    rw [not_or] at hc
    exact (w478533.2.2.2.2.2.1 p _ _ ha hb hc.1 hc.2).1 τ₂ (hx v)
  have hu : IsUnit S.det := isUnit_iff_ne_zero.mpr hd
  have hT : ∀ v, (S⁻¹ * S').mulVec v = v ∨ (S⁻¹ * S').mulVec v = -v := by
    intro v
    rw [← Matrix.mulVec_mulVec]
    rcases w527694 v with h | h
    · left
      rw [h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S hu, Matrix.one_mulVec]
    · right
      rw [h, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S hu, Matrix.one_mulVec]
  have w865022 : S' = S * (S⁻¹ * S') := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv S hu, Matrix.one_mul]
  rcases w637665 hT with h | h
  · left
    rw [w865022, h, Matrix.mul_one]
  · right
    rw [w865022, h, Matrix.mul_neg, Matrix.mul_one]

end w387988.v622112
