module

public import P.M32793

@[expose] public section

noncomputable section

open MeasureTheory

namespace w920300.w716291

theorem w073007 {a₀ U : ℝ} (ha : 0 < a₀) {h : ℝ → ℝ} (hh : ∀ u, 0 ≤ h u)
    (hi : IntegrableOn (fun μ => h (Real.log (a₀ / μ))) (Set.Ioi 0)) :
    a₀ * ∫ u in (0 : ℝ)..U, h u * Real.exp (-u) ≤ ∫ μ in Set.Ioi 0, h (Real.log (a₀ / μ)) := by
  have hg0 : 0 ≤ ∫ μ in Set.Ioi 0, h (Real.log (a₀ / μ)) :=
    setIntegral_nonneg measurableSet_Ioi fun μ _ => hh _
  rcases le_or_gt U 0 with hU | hU
  · have h1 : 0 ≤ ∫ u in U..0, h u * Real.exp (-u) :=
      intervalIntegral.integral_nonneg hU fun u _ => mul_nonneg (hh u) (Real.exp_pos _).le
    rw [intervalIntegral.integral_symm]
    nlinarith
  · have hd : ∀ x ∈ Set.Ioo (0 : ℝ) U, HasDerivWithinAt (fun u => a₀ * Real.exp (-u))
        (-(a₀ * Real.exp (-x))) (Set.Ioo (0 : ℝ) U) x := by
      intro x _
      have : HasDerivAt (fun u => a₀ * Real.exp (-u)) (a₀ * (Real.exp (-x) * -1)) x :=
        ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_mul a₀
      convert this.hasDerivWithinAt using 1
      ring
    have hinj : Set.InjOn (fun u => a₀ * Real.exp (-u)) (Set.Ioo (0 : ℝ) U) := by
      intro x _ y _ hxy
      have h1 := Real.exp_injective (mul_left_cancel₀ ha.ne' hxy)
      linarith
    have w144612 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj
      (fun μ => h (Real.log (a₀ / μ)))
    have hs : ∫ x in Set.Ioo (0 : ℝ) U, |-(a₀ * Real.exp (-x))| • h (Real.log (a₀ / (a₀ * Real.exp (-x)))) =
        a₀ * ∫ u in (0 : ℝ)..U, h u * Real.exp (-u) := by
      rw [intervalIntegral.integral_of_le hU.le, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
      have hx : a₀ / (a₀ * Real.exp (-x)) = Real.exp x := by
        rw [div_mul_eq_div_div, div_self ha.ne', Real.exp_neg, one_div, inv_inv]
      simp only [smul_eq_mul, abs_neg, abs_of_pos (mul_pos ha (Real.exp_pos _)), hx, Real.log_exp]
      ring
    have w102701 : (fun u => a₀ * Real.exp (-u)) '' Set.Ioo (0 : ℝ) U ⊆ Set.Ioi 0 := by
      rintro _ ⟨u, -, rfl⟩
      exact mul_pos ha (Real.exp_pos _)
    rw [← hs, ← w144612]
    exact setIntegral_mono_set hi (ae_of_all _ fun μ => hh _) w102701.eventuallyLE

end w920300.w716291
