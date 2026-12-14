import P.M79129
import Mathlib.LinearAlgebra.Matrix.Gershgorin

namespace w403962

theorem w495598 : w799791 := by
  intro hD ι _ _ Λ U B hU hB w432405 hN
  set M : ℝ := Nat.cast (Fintype.card ι)
  set r : ℝ := √(M / B)
  choose v w973153 w573381 using fun b : ι ↦ hD ι Λ U B hU hB w432405 hN (Pi.single b (M * r))
  have hU' : (0 : ℝ) < U := by exact_mod_cast hU
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hoff : ∀ b i, i ≠ b → |(v b i : ℝ)| ≤ U * (r / 2) := fun b i hi ↦ by
    simpa [Pi.single_apply, hi, M, r] using w573381 b i
  have hdiag : ∀ b, |(v b b : ℝ) - U * (M * r)| ≤ U * (r / 2) := fun b ↦ by
    simpa [M, r] using w573381 b b
  refine ⟨v, w973153, fun h0 ↦ ?_, fun b i ↦ ?_⟩
  · refine det_ne_zero_of_sum_row_lt_diag (A := (Matrix.of v).map ((↑) : ℤ → ℝ)) (fun k ↦ ?_) ?_
    · have hk : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨k⟩
      have hM : 0 < M := Nat.cast_pos.mpr hk
      have w967578 : 0 < r := Real.sqrt_pos.mpr (by positivity)
      have hcard : ((Finset.univ.erase k).card : ℝ) = M - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
          Nat.cast_pred hk]
      simp only [Matrix.map_apply, Matrix.of_apply, Real.norm_eq_abs]
      calc ∑ j ∈ Finset.univ.erase k, |(v k j : ℝ)|
          ≤ ∑ _j ∈ Finset.univ.erase k, U * (r / 2) :=
            Finset.sum_le_sum fun j hj ↦ hoff k j (Finset.ne_of_mem_erase hj)
        _ = (M - 1) * (U * (r / 2)) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
        _ < U * (M * r) - U * (r / 2) := by nlinarith [mul_pos (mul_pos hU' hM) w967578]
        _ ≤ |(v k k : ℝ)| := by
            linarith [abs_sub_abs_le_abs_sub (U * (M * r)) (v k k : ℝ),
              abs_sub_comm (U * (M * r)) (v k k : ℝ), le_abs_self (U * (M * r)), hdiag k]
    · rw [← Int.cast_det, h0, Int.cast_zero]
  · have hMr : 0 ≤ U * (M * r) := by positivity
    rcases eq_or_ne i b with rfl | hi
    · nlinarith [abs_sub_abs_le_abs_sub (v i i : ℝ) (U * (M * r)), abs_of_nonneg hMr, hdiag i]
    · nlinarith [hoff b i hi]

end w403962
