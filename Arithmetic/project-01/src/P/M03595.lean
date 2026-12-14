import P.M02337

namespace w341306.w776185
open MvPolynomial
theorem w945029.bound {n k : ℕ} {g : w704041 n} (h : g.totalDegree ≤ k) (x : Fin n → ℂ) : ‖eval x g‖ ≤ size g * max 1 ‖x‖ ^ k := by
  rw [eval_eq', size, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α m => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ((Finset.prod_le_prod₀ (g := fun i => max 1 ‖x‖ ^ α i) (fun _ _ => norm_nonneg _) fun i _ => ?_).trans ?_) (norm_nonneg _)
  · rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm x i).trans (le_max_right _ _)) _
  · rw [Finset.prod_pow_eq_pow_sum]
    exact pow_le_pow_right₀ (le_max_left _ _) (((Finsupp.sum_fintype α (fun _ e => e) fun _ => rfl).ge.trans (le_totalDegree m)).trans h)
theorem w033793 : w296456 → v688080 := by
  intro h n d F g d2 f l
  obtain ⟨δ, δ0, ε, ε0, h⟩ := h n d F (by omega) f
  replace h := (h 0 (isHomogeneous_zero _ _ _) (by simpa [size] using δ0)).2
  rw [add_zero] at h
  refine ⟨size g ^ 2 * (1 + ε⁻¹ ^ 2), by positivity, fun x => ?_⟩
  have a := pow_le_pow_left₀ (norm_nonneg _) (w945029.bound l x) 2
  have s : 0 ≤ ∑ i, ‖eval x (pderiv i F)‖ ^ 2 := by positivity
  have b : ‖fun i => eval x (pderiv i F)‖ ^ 2 ≤ ∑ i, ‖eval x (pderiv i F)‖ ^ 2 := (Real.le_sqrt (norm_nonneg _) s).1 ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    fun i => Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖eval x (pderiv i F)‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)))
  have e : 0 ≤ ε⁻¹ ^ 2 := by positivity
  rw [mul_pow] at a
  rw [mul_assoc, ← mul_add]
  refine a.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rcases le_total ‖x‖ 1 with u | u
  · rw [max_eq_left u, one_pow, one_pow]
    nlinarith [mul_nonneg e s]
  · have c := pow_le_pow_left₀ (by positivity) ((le_inv_mul_iff₀ ε0).2 (le_of_mul_le_mul_right (h x) (one_pos.trans_le u))) 2
    rw [max_eq_right u]
    rw [mul_pow] at c
    nlinarith [mul_le_mul_of_nonneg_left b e]
end w341306.w776185
