import Mathlib

open Matrix
open scoped InnerProductSpace

namespace w341306.v972529
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {p : ℕ} (x : Fin p → V)

theorem v248192 (g : Matrix (Fin p) (Fin p) ℂ) : (gram ℂ fun a => ∑ b, g a b • x b).det = (‖g.det‖ ^ 2 : ℝ) * (gram ℂ x).det := by
  have e : gram ℂ (fun a => ∑ b, g a b • x b) = gᵀᴴ * gram ℂ x * gᵀ := by
    ext a b
    simp only [gram_apply, inner_sum, sum_inner, inner_smul_left, inner_smul_right, mul_apply, conjTranspose_apply, transpose_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => by rw [mul_comm]; rfl
  rw [e, det_mul, det_mul, det_conjTranspose, det_transpose, mul_right_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]

theorem bound {B : ℝ} (h : ∀ a, ‖x a‖ ≤ B) : ‖(gram ℂ x).det‖ ≤ p.factorial * B ^ (2 * p) := by
  have := det_le (A := gram ℂ x) (abv := NormedField.toAbsoluteValue ℂ) (x := B ^ 2) fun a b =>
    (norm_inner_le_norm (𝕜 := ℂ) (x a) (x b)).trans ((mul_le_mul (h a) (h b) (norm_nonneg _) ((norm_nonneg _).trans (h a))).trans_eq (sq B).symm)
  rwa [Fintype.card_fin, nsmul_eq_mul, ← pow_mul] at this

end w341306.v972529
