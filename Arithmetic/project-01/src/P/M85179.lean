import Mathlib
import P.M52385
import P.M27385
import P.M99660

noncomputable section
namespace w810138.w575238
open Matrix Complex
variable {g : ℕ}

private theorem w246617 (τ : w300491 g) : w805591 (w199037 τ) * w073643 τ = τ - w199037 τ := by
  simp [w805591, w073643, fromCols_mul_fromRows, sub_eq_add_neg]

private theorem w712565 {τ : w300491 g} (h : τ ∈ w499241 g) : (τ - w199037 τ)⁻¹ * (τ - w199037 τ) = 1 := by
  have hy : IsUnit (τ.map im).det := (Matrix.isUnit_iff_isUnit_det _).mp h.2.isUnit
  have w315725 : (τ.map im).map ofReal * ((τ.map im)⁻¹).map ofReal = 1 := by
    have e : ((τ.map im) * (τ.map im)⁻¹).map ofReal =
        (τ.map im).map ofReal * ((τ.map im)⁻¹).map ofReal := Matrix.map_mul (f := Complex.ofRealHom)
    rw [← e, Matrix.mul_nonsing_inv _ hy]
    simp
  have hw : (τ - w199037 τ) * ((2 * I)⁻¹ • ((τ.map im)⁻¹).map ofReal) = 1 := by
    rw [← w246617, w881643.w389883, Matrix.smul_mul, Matrix.mul_smul, w315725, smul_smul,
      mul_inv_cancel₀ (by simp), one_smul]
  exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse hw)

private theorem w285333 (τ₀ s : w300491 g) :
    toC (w237774 τ₀ s) * w073643 τ₀ = w073643 (w199037 τ₀) * (s * (τ₀ - w199037 τ₀)) := by
  rw [w881643.w482151, Matrix.add_mul, w881643.w037308]
  simp only [w596062, Matrix.mul_assoc, w881643.w399365, Matrix.mul_zero, add_zero, w246617]

private theorem w495744 {τ₀ s : w300491 g} (h : τ₀ ∈ w499241 g)
    (hd : ((τ₀ - w199037 τ₀)⁻¹ + s).det ≠ 0) :
    toC (1 + w237774 τ₀ s) * w073643 τ₀ = w073643 (w840275 τ₀ s) * (1 + s * (τ₀ - w199037 τ₀)) := by
  have h1 := w712565 h
  have h2 : ((τ₀ - w199037 τ₀)⁻¹ + s)⁻¹ * ((τ₀ - w199037 τ₀)⁻¹ + s) = 1 :=
    Matrix.nonsing_inv_mul _ (Ne.isUnit hd)
  have h3 : ((τ₀ - w199037 τ₀)⁻¹ + s)⁻¹ * (1 + s * (τ₀ - w199037 τ₀)) = τ₀ - w199037 τ₀ := by
    have : 1 + s * (τ₀ - w199037 τ₀) = ((τ₀ - w199037 τ₀)⁻¹ + s) * (τ₀ - w199037 τ₀) := by
      rw [Matrix.add_mul, h1]
    rw [this, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  have top : w840275 τ₀ s * (1 + s * (τ₀ - w199037 τ₀)) = τ₀ + w199037 τ₀ * (s * (τ₀ - w199037 τ₀)) := by
    rw [w840275, Matrix.add_mul, h3, Matrix.mul_add, Matrix.mul_one]
    abel
  rw [w881643.w081185, w881643.w220188, Matrix.add_mul, Matrix.one_mul, w285333]
  simp only [w073643, fromRows_mul, Matrix.one_mul, top]
  ext i j
  rcases i with i | i <;> simp

theorem w084832 {τ₀ : w300491 g} (h : τ₀ ∈ w499241 g) {s : w300491 g} (hs : s ∈ w739387 τ₀) :
    w040329 (w840275 τ₀ s) * (1 + w237774 τ₀ s) = (1 + w237774 τ₀ s) * w040329 τ₀ := by
  obtain ⟨hu, -, hd⟩ := (w083142 g τ₀ h).2.1 s hs
  have key := w495744 h hd
  apply w881643.w398535 h
  have lhs : toC (w040329 (w840275 τ₀ s) * (1 + w237774 τ₀ s)) * w073643 τ₀ =
      I • (w073643 (w840275 τ₀ s) * (1 + s * (τ₀ - w199037 τ₀))) := by
    rw [w881643.w128584, Matrix.mul_assoc, key, ← Matrix.mul_assoc, w881643.w450311 hu,
      Matrix.smul_mul]
  have rhs : toC ((1 + w237774 τ₀ s) * w040329 τ₀) * w073643 τ₀ =
      I • (w073643 (w840275 τ₀ s) * (1 + s * (τ₀ - w199037 τ₀))) := by
    rw [w881643.w128584, Matrix.mul_assoc, w881643.w450311 h, Matrix.mul_smul, key]
  rw [lhs, rhs]

end w810138.w575238
