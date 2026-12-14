import P.M47487

set_option autoImplicit false
noncomputable section
open Complex
open Matrix hiding vec
open scoped ComplexOrder

namespace w675311.w776185
namespace w400965
variable {n : ℕ}

theorem w464246 (X : E n →L[ℝ] E n) (w : E n) : v034485 X w = (1 / 2 : ℝ) • (X w + I • X (I • w)) := rfl

theorem w942729 {A : E n →L[ℝ] E n} (h : w368574 A) (c : ℂ) (w : E n) : A (c • w) = c • A w := by
  have e : ∀ y : E n, c • y = c.re • y + c.im • I • y := fun y => by
    conv_lhs => rw [← re_add_im c, add_smul, mul_smul]
    rfl
  rw [e, map_add, map_smul, map_smul, h, ← e]

theorem v481252 {A : E n →L[ℝ] E n} (h : w368574 A) (w : E n) : A w = v511422 A *ᵥ w := by
  have e : w = ∑ j, w j • (Pi.single j 1 : E n) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  ext i
  conv_lhs => rw [e, map_sum]
  simp [w942729 h, v511422, mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem v409239 {A : E n →L[ℝ] E n} (h : w368574 A) : A.det = ‖(v511422 A).det‖ ^ 2 := by
  have e : (A : E n →ₗ[ℝ] E n) = (toLin' (v511422 A)).restrictScalars ℝ := LinearMap.ext fun w => v481252 h w
  rw [ContinuousLinearMap.det, e, LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_apply, normSq_eq_norm_sq]

theorem w874362 {A : E n →L[ℝ] E n} (h : w368574 A) (B : E n →L[ℝ] E n) : v511422 (A ∘L B) = v511422 A * v511422 B :=
  Matrix.ext fun i j => congrFun (v481252 h (B (Pi.single j 1))) i

theorem w685942 (J : w427199 n) : (J.map (starRingEnd ℂ)).det = starRingEnd ℂ J.det := ((starRingEnd ℂ).map_det J).symm

theorem w130284 (J : w427199 n) : (J.map (starRingEnd ℂ))ᴴ = Jᵀ := by
  ext i j
  simp

def v182749 (J : w427199 n) : E n →L[ℝ] E n := (LinearMap.toContinuousLinearMap (toLin' J)).restrictScalars ℝ
theorem w372920 (J : w427199 n) (w : E n) : v182749 J w = J *ᵥ w := rfl
theorem w400293 (J : w427199 n) : w368574 (v182749 J) := fun y => mulVec_smul J I y
theorem w992786 (J : w427199 n) : v511422 (v182749 J) = J := by
  ext i j
  simp [v511422, w372920]
theorem w092331 {J K : w427199 n} (h : J * K = 1) : v182749 J ∘L v182749 K = .id ℝ _ := ContinuousLinearMap.ext fun w => by
  show J *ᵥ K *ᵥ w = w
  rw [mulVec_mulVec, h, one_mulVec]

open scoped MatrixOrder in
theorem w022064 {g : w427199 n} (h : g.PosDef) : ∃ B : w427199 n, g = Bᴴ * B := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 h.posSemidef.nonneg

end w400965
open w400965

theorem w332893 : w175199 := by
  intro n
  refine ⟨fun A h => ⟨v409239 h, v481252 h, w874362 h, fun X => ⟨?_, ?_⟩, ?_, fun g => ⟨fun B => ?_, fun w => ?_, ?_, fun p d => ?_⟩⟩,
    fun g p => ?_, fun a X Y => ⟨?_, ?_⟩⟩
  · refine ContinuousLinearMap.ext fun w => ?_
    show v034485 _ w = A (v034485 X w)
    rw [w464246, w464246, A.map_smul, A.map_add, h]
    rfl
  · refine ContinuousLinearMap.ext fun w => ?_
    show v034485 _ w = v034485 X (A w)
    rw [w464246, w464246, ← h]
    rfl
  · refine ContinuousLinearMap.ext fun w => ?_
    rw [w464246, h, smul_smul, I_mul_I]
    simp
  · simp only [pull, w874362 h, transpose_mul, Matrix.map_mul, Matrix.mul_assoc]
  · have e : star (v511422 A *ᵥ w) = (v511422 A).map (starRingEnd ℂ) *ᵥ star w := by
      ext i
      simp [mulVec, dotProduct]
    rw [w671236, w671236, pull, v481252 h, e, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  · rw [pull, det_mul, det_mul, det_transpose, w685942, v409239 h, ← normSq_eq_norm_sq, ← mul_conj]
    ring
  · rw [pull, ← w130284]
    refine p.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 fun e => d ?_)))
    rw [w685942, map_eq_zero] at e
    rw [v409239 h, e, norm_zero, zero_pow two_ne_zero]
  · have d := p.det_pos
    obtain ⟨B, rfl⟩ := w022064 p
    have d0 : (B.map (starRingEnd ℂ)).det ≠ 0 := fun e => by
      rw [w685942, map_eq_zero] at e
      rw [det_mul, e, mul_zero] at d
      exact d.ne rfl
    have u := isUnit_iff_ne_zero.2 d0
    refine ⟨(Complex.pos_iff.1 d).1, Complex.ext rfl (Complex.pos_iff.1 d).2.symm, v182749 (B.map (starRingEnd ℂ)), v182749 (B.map (starRingEnd ℂ))⁻¹,
      w400293 _, w400293 _, w092331 (mul_nonsing_inv _ u), w092331 (nonsing_inv_mul _ u), ?_, ?_⟩
    · rw [v409239 (w400293 _), w992786]
      exact pow_pos (norm_pos_iff.2 d0) 2
    · rw [pull, w992786, Matrix.mul_one]
      congr 1
      ext i j
      simp
  · refine ContinuousLinearMap.ext fun w => ?_
    show v034485 _ w = a • v034485 X w + v034485 Y w
    rw [w464246, w464246, w464246]
    ext i
    simp only [_root_.add_apply, _root_.smul_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, real_smul]
    ring
  · refine ContinuousLinearMap.ext fun w => ?_
    rw [w464246, w464246, w464246, smul_smul I I w, I_mul_I, neg_one_smul, map_neg]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, real_smul]
    push_cast
    linear_combination (-4⁻¹ * X w i) * I_mul_I

end w675311.w776185
