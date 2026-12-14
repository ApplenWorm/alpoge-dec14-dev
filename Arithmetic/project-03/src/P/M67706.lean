module
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

namespace w439130.w056416

open Matrix
open scoped MatrixOrder

theorem w789443 {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.PosSemidef) : 1 ≤ (1 + P).det := by
  obtain ⟨u, hu⟩ : ∃ u : unitaryGroup n ℝ, u = hP.1.eigenvectorUnitary := ⟨_, rfl⟩
  have hspec : P = (u : Matrix n n ℝ) * diagonal (RCLike.ofReal ∘ hP.1.eigenvalues) *
      (star u : Matrix n n ℝ) := by
    rw [hu]; exact hP.1.spectral_theorem
  have hUs : (u : Matrix n n ℝ) * star (u : Matrix n n ℝ) = 1 :=
    Unitary.mul_star_self_of_mem u.2
  have hD : diagonal (fun i => 1 + hP.1.eigenvalues i) =
      1 + diagonal (RCLike.ofReal ∘ hP.1.eigenvalues) := by
    rw [← diagonal_one, diagonal_add]; congr 1
  have h1 : 1 + P = (u : Matrix n n ℝ) * diagonal (fun i => 1 + hP.1.eigenvalues i) *
      (star u : Matrix n n ℝ) := by
    rw [hD, mul_add, add_mul, mul_one, hUs, ← hspec]
  rw [h1, det_mul, det_mul, mul_comm (det (u : Matrix n n ℝ)), mul_assoc, ← det_mul,
    hUs, det_one, mul_one, det_diagonal]
  exact Finset.one_le_prod₀ fun i _ => le_add_of_nonneg_right (hP.eigenvalues_nonneg i)

theorem w648157 {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ}
    (hB : B.PosDef) (hAB : (A - B).PosSemidef) : B.det ≤ A.det := by
  obtain ⟨L, hL⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.posSemidef.nonneg
  rw [star_eq_conjTranspose] at hL
  have w454687 : B.det = L.det * L.det := by
    rw [hL, det_mul, det_conjTranspose, star_trivial]
  have w262360 : L.det ≠ 0 := by
    intro h0
    have := hB.det_pos
    rw [w454687, h0, mul_zero] at this
    exact lt_irrefl _ this
  have w161208 : IsUnit L := (isUnit_iff_isUnit_det L).mpr (isUnit_iff_ne_zero.mpr w262360)
  set M := L⁻¹
  have w944725 : L * M = 1 := mul_nonsing_inv L ((isUnit_iff_isUnit_det L).mp w161208)
  have w332441 : Mᴴ * B * M = 1 := by
    rw [hL, ← mul_assoc, ← conjTranspose_mul, mul_assoc, w944725, conjTranspose_one, one_mul]
  have hP : (Mᴴ * (A - B) * M).PosSemidef := hAB.conjTranspose_mul_mul_same M
  have w571516 : Mᴴ * A * M = 1 + Mᴴ * (A - B) * M := by
    rw [mul_sub, sub_mul, w332441, add_sub_cancel]
  have key := w789443 hP
  rw [← w571516, det_mul, det_mul, det_conjTranspose, star_trivial] at key
  have w860498 : M.det * B.det * M.det = 1 := by
    have := congrArg det w332441
    rwa [det_mul, det_mul, det_one, det_conjTranspose, star_trivial] at this
  have hM2 : 0 < M.det * M.det := mul_self_pos.mpr (by
    intro h0; rw [h0, zero_mul, zero_mul] at w860498; exact zero_ne_one w860498)
  nlinarith [w860498, key, hM2]

end w439130.w056416
