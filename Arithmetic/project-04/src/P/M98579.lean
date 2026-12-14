import P.M04318
import P.M58051

noncomputable section

open Matrix

namespace w439130.w772194.v795747.w438592.w265599.w842259

open w439130.w772194
open w439130.w772194.w438592.w265599.w655506
open w439130.w772194.w438592.w265599.w093113

private theorem w250604 {N P R : ℕ} {s : Fin R → v506607 N} {w : Fin R → v506607 P}
    (w441061 : ∀ d : v506607 R, ∑ i, d i • w i = 0 → ∑ i, d i • s i = 0) :
    ∃ G : v506607 P →ₗ[ℂ] v506607 N, ∀ d : v506607 R, G (∑ i, d i • w i) = ∑ i, d i • s i := by
  set W := Fintype.linearCombination ℂ w with hW
  set F := Fintype.linearCombination ℂ s with hF
  have hle : LinearMap.ker W ≤ LinearMap.ker F := fun d hd => by
    simp only [LinearMap.mem_ker, hW, hF, Fintype.linearCombination_apply] at hd ⊢
    exact w441061 d hd
  obtain ⟨G, hG⟩ := LinearMap.exists_extend ((LinearMap.ker W).liftQ F hle ∘ₗ W.quotKerEquivRange.symm.toLinearMap)
  refine ⟨G, fun d => ?_⟩
  have h1 := LinearMap.congr_fun hG ⟨W d, LinearMap.mem_range_self W d⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply] at h1
  simpa only [hW, hF, Fintype.linearCombination_apply] using h1

private theorem w131470 {N P : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin P) ℂ) (v : v506607 P) : w098123 (Gᴴ * H * G) v = w098123 H (G *ᵥ v) := by
  unfold w098123
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

private theorem w300723 {N P R : ℕ} (G : Matrix (Fin N) (Fin P) ℂ) (w : Fin R → v506607 P)
    (h : Matrix (Fin R) (Fin R) ℂ) : G * w237570 w h * Gᴴ = w237570 (fun i => G *ᵥ w i) h := by
  unfold w237570
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

theorem w932715 {N P R n : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    {h : Matrix (Fin R) (Fin R) ℂ} {u : v506607 P} {s : Fin R → v506607 N} {w : Fin R → v506607 P}
    {c : Fin n → v506607 R} (hu : w142498 u = 1) (hH : H.IsHermitian) (hh : h.IsHermitian)
    (w441061 : ∀ d : v506607 R, ∑ i, d i • w i = 0 → ∑ i, d i • s i = 0)
    (hu0 : ∃ d : v506607 R, ∑ i, d i • w i = u ∧ H *ᵥ ∑ i, d i • s i = 0)
    (hb : ∀ ξ : v506607 P, ξ ⬝ᵥ u = 0 → w142498 (fun j => ξ ⬝ᵥ ∑ i, c j i • w i) = w098123 h fun i => ξ ⬝ᵥ w i) :
    ∑ j, w098123 H (∑ i, c j i • s i) = (H * w237570 s h).trace.re := by
  classical
  obtain ⟨G, hG⟩ := w250604 w441061
  set w141995 := LinearMap.toMatrix' G with w723505
  have w405861 : ∀ v, w141995 *ᵥ v = G v := fun v => LinearMap.toMatrix'_mulVec G v
  have w089497 : ∀ i, w141995 *ᵥ w i = s i := fun i => by
    have := hG (Pi.single i 1)
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    rw [w405861, this]
  obtain ⟨d, hdu, w702439⟩ := hu0
  have w837062 : (w141995ᴴ * H * w141995).IsHermitian := isHermitian_conjTranspose_mul_mul w141995 hH
  have w994736 : (w141995ᴴ * H * w141995) *ᵥ u = 0 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, w405861, ← hdu, hG, w702439, Matrix.mulVec_zero]
  have key := w504595 hu w837062 w994736 hh hb
  have hL : ∀ j, w098123 (w141995ᴴ * H * w141995) (∑ i, c j i • w i) = w098123 H (∑ i, c j i • s i) := fun j => by
    rw [w131470, w405861, hG]
  simp only [hL] at key
  rw [key, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    w300723]
  simp only [w089497]

end w439130.w772194.v795747.w438592.w265599.w842259
