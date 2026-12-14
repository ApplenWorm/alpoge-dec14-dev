import P.M11240

noncomputable section

namespace w439130.w772194.w348854

open w439130.w772194

variable {N : ℕ}

theorem w584610 (v : v506607 N) : 0 ≤ w142498 v := by
  unfold w142498; positivity

theorem w124187 (c : ℂ) (y : v506607 N) : w142498 (c • y) = ‖c‖ ^ 2 * w142498 y := by
  unfold w142498; rw [Finset.mul_sum]; congr 1; ext i; simp [mul_pow]

theorem w138283 (a b : v506607 N) : w142498 (a - b) ≤ 2 * w142498 a + 2 * w142498 b := by
  unfold w142498; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (a i) (b i)) 2
  nlinarith [sq_nonneg (‖a i‖ - ‖b i‖)]

theorem w290462 (a b : v506607 N) : ‖star a ⬝ᵥ b‖ ≤ w142498 a + w142498 b := by
  unfold w142498 dotProduct
  rw [← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Pi.star_apply, norm_star]
  nlinarith [sq_nonneg (‖a i‖ - ‖b i‖), norm_nonneg (a i), norm_nonneg (b i)]

theorem w243402 {M : ℝ} {v : v506607 N} (h : ‖v‖ ≤ M) : w142498 v ≤ N * M ^ 2 := by
  unfold w142498
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, M ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm v i).trans h) 2
    _ = N * M ^ 2 := by simp

theorem w540380 (a b : v506607 N) (c : ℂ) :
    w142498 (a - c • b) = w142498 a + ‖c‖ ^ 2 * w142498 b - 2 * (c * star (star b ⬝ᵥ a)).re := by
  unfold w142498 dotProduct
  rw [star_sum, Finset.mul_sum, Finset.mul_sum, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  congr 1; ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, Complex.sq_norm, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, star_mul']
  ring

theorem w612437 (v : v506607 N) : ‖v‖ ^ 2 ≤ w142498 v := by
  have h0 : 0 ≤ w142498 v := Finset.sum_nonneg fun i _ => by positivity
  have h : ‖v‖ ≤ Real.sqrt (w142498 v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (w142498 v) ^ 2 := by gcongr
    _ = w142498 v := Real.sq_sqrt h0

theorem w086785 : Continuous (w142498 : v506607 N → ℝ) := by
  unfold w142498
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

theorem w257996 {v : v506607 N} (w573381 : v ≠ 0) : w142498 v ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp w573381
  have h1 : 0 < ‖v i‖ ^ 2 := by positivity
  have h2 : ‖v i‖ ^ 2 ≤ w142498 v :=
    Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  linarith

end w439130.w772194.w348854
