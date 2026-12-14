import P.M77963
import P.M93026
import P.M06226
import P.M60207

set_option autoImplicit false
noncomputable section
namespace w399838.w276988
open Matrix
open w810138 (w163463 w654877)

theorem w309392 : w718370 := fun κ _ _ R hR hκ Q B P P' Z χ ν e z w d s h0 t => by
  have w588463 : 1 ≤ R := by unfold w524132 at hR; omega
  have w765278 : (0 : ℝ) < R := by exact_mod_cast w588463
  obtain ⟨C, hC, H⟩ := w810138.w394268 κ (1 / R) (by positivity) R hR hκ (by rw [one_div, inv_inv])
  have e' : P' * P = 1 := mul_eq_one_comm.1 e
  have e2 : ∀ X : Matrix κ κ ℝ, P * (P' * X) = X := fun X => by rw [← Matrix.mul_assoc, e, Matrix.one_mul]
  have w694113 : ∀ X : Matrix κ κ ℝ, P'ᵀ * (Pᵀ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, ← transpose_mul, e, transpose_one, Matrix.one_mul]
  have u : IsUnit (Pᵀ * Q * P).det := by
    have := isUnit_det_of_right_inverse e
    rw [det_mul, det_mul, det_transpose]; exact (this.mul d.isUnit).mul this
  have s' : (w163463 Z)ᵀ * (Pᵀ * Q * P) = Pᵀ * Q * P * w163463 Z := by
    rw [z]
    simp only [transpose_mul, Matrix.mul_assoc, e2, w694113]
    rw [← Matrix.mul_assoc _ Q, s, Matrix.mul_assoc]
  have w317680 : (w163463 Z * w163463 Z).trace ≤ ν := by
    rw [z]
    simp only [Matrix.mul_assoc, e2]
    rwa [trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, e, Matrix.mul_one]
  have B' := H (Pᵀ * Q * P) χ ν {Z} w h0 (fun A h => by
      rw [Set.mem_singleton_iff.1 h, s', trace_mul_comm, Matrix.mul_assoc _ _ (w163463 Z), nonsing_inv_mul_cancel_left _ _ u]
      exact w317680) Z rfl
    (Submodule.subset_span ⟨Z, rfl, by rw [Matrix.mul_assoc _⁻¹, s', nonsing_inv_mul_cancel_left _ _ u]⟩)
  have C1 : C ≤ A 1 R := hC.trans (by exact_mod_cast w129206 (k := 5) w588463 le_rfl)
  exact fun i j => (B' i j).trans (mul_le_mul_of_nonneg_right C1 h0.le)

end w399838.w276988
