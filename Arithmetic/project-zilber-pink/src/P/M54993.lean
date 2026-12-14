import P.M27608

set_option autoImplicit false
noncomputable section
namespace w056784.C.w482878
open Complex Metric

theorem w857491 (j : ℕ) {x ρ : ℝ} (h0 : 0 ≤ x) (hρ : 0 < ρ) (h : x ≤ ρ / 2) : j * x ^ (j - 1) ≤ ρ⁻¹ * ρ ^ j := by
  cases j with
  | zero => simp [hρ.le]
  | succ j =>
    have e : ((j + 1 : ℕ) : ℝ) ≤ 2 ^ j := by exact_mod_cast Nat.lt_two_pow_self
    rw [Nat.add_sub_cancel, pow_succ', inv_mul_cancel_left₀ hρ.ne']
    calc _ ≤ 2 ^ j * (ρ / 2) ^ j := by gcongr
      _ = _ := by rw [← mul_pow]; congr 1; ring

theorem v680860 : w482878 := by
  intro V _ _ ι c ℓ j v s ρ hs hρ h
  let f : ι → V × ℂ → ℂ := fun n p => c n * exp (ℓ n p.1) * p.2 ^ j n
  let f' : ι → V × ℂ → V × ℂ →L[ℂ] ℂ := fun n p =>
    (c n * exp (ℓ n p.1) * (j n * p.2 ^ (j n - 1))) • ContinuousLinearMap.snd ℂ V ℂ +
      (c n * exp (ℓ n p.1) * p.2 ^ j n) • (ℓ n).comp (ContinuousLinearMap.fst ℂ V ℂ)
  have hd : ∀ n p, HasFDerivAt (f n) (f' n p) p := fun n p => by
    have w456038 : HasFDerivAt (fun p : V × ℂ => c n * exp (ℓ n p.1))
        (c n • exp (ℓ n p.1) • (ℓ n).comp (ContinuousLinearMap.fst ℂ V ℂ)) p :=
      (((ℓ n).comp (ContinuousLinearMap.fst ℂ V ℂ)).hasFDerivAt.cexp).const_mul (c n)
    have w475049 : HasFDerivAt (fun p : V × ℂ => p.2 ^ j n) ((j n * p.2 ^ (j n - 1)) • ContinuousLinearMap.snd ℂ V ℂ) p :=
      (hasDerivAt_pow (j n) p.2).comp_hasFDerivAt p (ContinuousLinearMap.snd ℂ V ℂ).hasFDerivAt
    refine (w456038.mul w475049).congr_fderiv ?_
    simp only [f', smul_smul, mul_comm (p.2 ^ j n)]
  have w575353 : 0 < min (s / 2) (ρ / 2) := by positivity
  have b : ∀ n, ∀ p ∈ ball ((v, 0) : V × ℂ) (min (s / 2) (ρ / 2)), ‖p.2‖ ≤ ρ / 2 ∧
      ‖c n * exp (ℓ n p.1)‖ * Real.exp (s / 2 * ‖ℓ n‖) ≤ ‖c n‖ * Real.exp ((ℓ n v).re + s * ‖ℓ n‖) := fun n p hp => by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, lt_min_iff, lt_min_iff, dist_zero_right, dist_eq_norm] at hp
    refine ⟨hp.2.2.le, ?_⟩
    rw [norm_mul, norm_exp, mul_assoc, ← Real.exp_add]
    have k : (ℓ n (p.1 - v)).re ≤ ‖ℓ n‖ * (s / 2) :=
      (re_le_norm _).trans (((ℓ n).le_opNorm _).trans (mul_le_mul_of_nonneg_left hp.1.1.le (norm_nonneg _)))
    rw [map_sub, sub_re] at k
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (norm_nonneg _)
  have w747348 : ∀ n, ∀ p ∈ ball ((v, 0) : V × ℂ) (min (s / 2) (ρ / 2)),
      ‖c n * exp (ℓ n p.1)‖ ≤ ‖c n‖ * Real.exp ((ℓ n v).re + s * ‖ℓ n‖) := fun n p hp =>
    (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))).trans (b n p hp).2
  have w583709 : ∀ n, ∀ p ∈ ball ((v, 0) : V × ℂ) (min (s / 2) (ρ / 2)), ‖p.2 ^ j n‖ ≤ ρ ^ j n := fun n p hp => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ((b n p hp).1.trans (by linarith)) _
  have hb : ∀ n, ∀ p ∈ ball ((v, 0) : V × ℂ) (min (s / 2) (ρ / 2)),
      ‖f' n p‖ ≤ (ρ⁻¹ + 2 / s) * (‖c n‖ * Real.exp ((ℓ n v).re + s * ‖ℓ n‖) * ρ ^ j n) := fun n p hp => by
    rw [add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, norm_mul _ (_ * _), mul_left_comm ρ⁻¹]
      refine (mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.norm_snd_le ..)).trans
        (mul_le_mul (w747348 n p hp) ?_ (norm_nonneg _) (by positivity))
      rw [norm_mul, norm_pow, Complex.norm_natCast]
      exact w857491 _ (norm_nonneg _) hρ (b n p hp).1
    · have k : ‖(ℓ n).comp (ContinuousLinearMap.fst ℂ V ℂ)‖ ≤ 2 / s * Real.exp (s / 2 * ‖ℓ n‖) := by
        refine (((ℓ n).opNorm_comp_le _).trans
          (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..))).trans ?_
        rw [div_mul_eq_mul_div, le_div_iff₀ hs]
        linarith [Real.add_one_le_exp (s / 2 * ‖ℓ n‖)]
      rw [norm_smul, norm_mul _ (_ ^ _)]
      calc _ ≤ ‖c n * exp (ℓ n p.1)‖ * ρ ^ j n * (2 / s * Real.exp (s / 2 * ‖ℓ n‖)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (w583709 n p hp) (norm_nonneg _)) k (norm_nonneg _) (by positivity)
        _ = 2 / s * (‖c n * exp (ℓ n p.1)‖ * Real.exp (s / 2 * ‖ℓ n‖) * ρ ^ j n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (b n p hp).2 (by positivity)) (by positivity)
  have s0 : Summable fun n => f n (v, 0) := Summable.of_norm_bounded h fun n => by
    rw [norm_mul]
    exact mul_le_mul (w747348 n _ (mem_ball_self w575353)) (w583709 n _ (mem_ball_self w575353)) (norm_nonneg _) (by positivity)
  exact contDiffAt_one_iff.2 ⟨fun p => ∑' n, f' n p, _, ball_mem_nhds _ w575353,
    continuousOn_tsum (fun n => Continuous.continuousOn (by simp only [f']; fun_prop)) (h.mul_left _) hb,
    fun p hp => hasFDerivAt_tsum_of_isPreconnected (h.mul_left _) isOpen_ball (convex_ball _ _).isPreconnected
      (fun n p _ => hd n p) hb (mem_ball_self w575353) s0 hp⟩

end w056784.C.w482878
