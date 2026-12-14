import Mathlib
import P.M08264

namespace v648205

namespace w052580

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable (hFE : w230043) (K : Type) [Field K] [NumberField K]

theorem w400112 : Differentiable ℂ (w543472 hFE K) := by
  unfold w543472
  have hd : ((|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
    have := NumberField.discr_ne_zero K
    exact_mod_cast (abs_pos.mpr (by exact_mod_cast this : (discr K : ℝ) ≠ 0)).ne'
  refine (((v481545.w467062 hFE K).mul ?_).mul
    (differentiable_Gammaℝ_inv.pow _)).mul (differentiable_Gammaℂ_inv.pow _)
  intro s
  exact ((differentiable_id.neg.div_const (2 : ℂ)) s).const_cpow (Or.inl hd)

theorem w620411 : w543472 hFE K 0 = 0 := by
  unfold w543472
  have h1 : Gammaℝ 0 = 0 := by simp [Gammaℝ_def, Complex.Gamma_zero]
  have h2 : Gammaℂ 0 = 0 := by simp [Gammaℂ_def, Complex.Gamma_zero]
  rw [h1, h2, inv_zero]
  have hr := card_add_two_mul_card_eq_rank K
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hr1 : nrRealPlaces K = 0
  · have w367731 : nrComplexPlaces K ≠ 0 := by omega
    rw [zero_pow w367731, mul_zero]
  · rw [zero_pow hr1, mul_zero, zero_mul]

theorem w664041 : Differentiable ℂ (w180528 hFE K) := by
  unfold w180528
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr
    (w400112 hFE K).differentiableOn

theorem w130175 {s : ℂ} (hs : s ≠ 0) : w180528 hFE K s = w543472 hFE K s / s := by
  unfold w180528
  rw [dslope_of_ne _ hs, slope_def_field, w620411, sub_zero, sub_zero]

end w052580

end v648205
