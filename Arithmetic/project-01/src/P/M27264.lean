import Mathlib

open scoped ContDiff
namespace w675311.w776185.w130405

theorem v485831 {A B D : ℂ} {e : ℝ} (hd : 0 < D.re) (de : D = (D.re : ℝ)) (e0 : 0 ≤ e) (h : A.re ≤ e ^ 2 * B.re) :
    Real.sqrt (A / D).re ≤ e * Real.sqrt (B / D).re := by
  rw [de, Complex.div_ofReal_re, Complex.div_ofReal_re, ← Real.sqrt_sq e0, ← Real.sqrt_mul (sq_nonneg _), ← mul_div_assoc]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h hd.le)

theorem v345744 {r : ℕ} (j : Fin r) : ∑ i, ‖(1 : Matrix (Fin r) (Fin r) ℂ) i j‖ ^ 2 = 1 := by
  rw [Finset.sum_eq_single j (fun i _ n => by simp [Matrix.one_apply_ne n]) (by simp)]
  simp

theorem v248192 {n : ℕ} {W U : (Fin n → ℂ) → Fin n → ℂ} {y : Fin n → ℂ} (p : ContDiffAt ℝ ∞ W y) (q : ContDiffAt ℝ ∞ U y) (a : ℂ) :
    ContDiffAt ℝ ∞ (a • W + U) y ∧ fderiv ℝ (a • W + U) y = a • fderiv ℝ W y + fderiv ℝ U y :=
  ⟨(p.const_smul a).add q,
    (((p.differentiableAt (by simp)).hasFDerivAt.const_smul a).add (q.differentiableAt (by simp)).hasFDerivAt).fderiv⟩

theorem w238708 {n : ℕ} {A : (Fin n → ℂ) →L[ℝ] Fin n → ℂ} {M : Matrix (Fin n) (Fin n) ℂ} (h : ∀ w, A w = M.mulVec w) (a : ℂ)
    (X Y B : (Fin n → ℂ) →L[ℝ] Fin n → ℂ) : A ∘L (a • X + Y) ∘L B = a • (A ∘L X ∘L B) + A ∘L Y ∘L B :=
  ContinuousLinearMap.ext fun w => by
    show A (a • X (B w) + Y (B w)) = a • A (X (B w)) + A (Y (B w))
    rw [map_add, h (a • _), Matrix.mulVec_smul, ← h]

theorem w314679 {n : ℕ} (j : Fin n) (a : ℂ) (X Y : (Fin n → ℂ) →L[ℝ] Fin n → ℂ) :
    (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℝ] ℂ) ∘L (a • X + Y) =
      a • ((ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℝ] ℂ) ∘L X) + (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℝ] ℂ) ∘L Y :=
  ContinuousLinearMap.ext fun _ => rfl

theorem w301269 {M F : Type} [AddCommGroup F] [Module ℂ F] (μ μ' : M → F) : μ - μ' = (-1 : ℂ) • μ' + μ := by
  rw [neg_one_smul, neg_add_eq_sub]

end w675311.w776185.w130405
