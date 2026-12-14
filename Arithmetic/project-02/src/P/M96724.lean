import P.M05499

noncomputable section

namespace w439130.w893729.w303889

open Module w902588 IntermediateField NumberField w848704 v010040 Polynomial
open w285463 (w588337 v624124 w486150 w338772)
open scoped Classical

namespace w393149

open MeasureTheory

theorem w589745 {δ r R : ℝ} (hδ : 0 < δ) (hr : 0 < r) (hrR : r ≤ R) :
    ∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal ρ *
        ENNReal.ofReal (min (|ρ| / r) (R / |ρ|) ^ δ / |ρ| ^ 2)
      ≤ ENNReal.ofReal (2 / δ * (R / r) ^ δ) := by
  have hR : 0 < R := hr.trans_le hrR
  rw [← Set.Ioc_union_Ioi_eq_Ioi hR.le]
  refine (lintegral_union_le _ _ _).trans ?_
  have h1 : ∫⁻ ρ in Set.Ioc 0 R, ENNReal.ofReal ρ *
        ENNReal.ofReal (min (|ρ| / r) (R / |ρ|) ^ δ / |ρ| ^ 2)
      ≤ ENNReal.ofReal ((R / r) ^ δ / δ) := by
    calc _ ≤ ∫⁻ ρ in Set.Ioc 0 R, ENNReal.ofReal (ρ ^ (δ - 1) / r ^ δ) := by
          refine setLIntegral_mono (by fun_prop) fun ρ hρ => ?_
          have w401770 : 0 < ρ := hρ.1
          rw [← ENNReal.ofReal_mul w401770.le, abs_of_pos w401770]
          apply ENNReal.ofReal_le_ofReal
          have hm : min (ρ / r) (R / ρ) ^ δ ≤ (ρ / r) ^ δ :=
            Real.rpow_le_rpow (le_min (div_nonneg w401770.le hr.le) (div_nonneg hR.le w401770.le))
              (min_le_left _ _) hδ.le
          rw [Real.div_rpow w401770.le hr.le] at hm
          rw [Real.rpow_sub_one w401770.ne']
          have hr' : 0 < r ^ δ := Real.rpow_pos_of_pos hr δ
          calc ρ * (min (ρ / r) (R / ρ) ^ δ / ρ ^ 2) ≤ ρ * ((ρ ^ δ / r ^ δ) / ρ ^ 2) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm (by positivity)) w401770.le
            _ = ρ ^ δ / ρ / r ^ δ := by field_simp
      _ = ENNReal.ofReal (∫ ρ in Set.Ioc 0 R, ρ ^ (δ - 1) / r ^ δ) := by
          rw [ofReal_integral_eq_lintegral_ofReal]
          · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).1
              ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).div_const _)
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
            exact div_nonneg (Real.rpow_nonneg hρ.1.le _) (Real.rpow_nonneg hr.le _)
      _ = _ := by
          rw [← intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_div,
            integral_rpow (Or.inl (by linarith))]
          congr 1
          rw [sub_add_cancel, Real.zero_rpow hδ.ne', sub_zero, Real.div_rpow hR.le hr.le]
          ring
  have h2 : ∫⁻ ρ in Set.Ioi R, ENNReal.ofReal ρ *
        ENNReal.ofReal (min (|ρ| / r) (R / |ρ|) ^ δ / |ρ| ^ 2)
      ≤ ENNReal.ofReal (1 / δ) := by
    calc _ ≤ ∫⁻ ρ in Set.Ioi R, ENNReal.ofReal (R ^ δ * ρ ^ (-δ - 1)) := by
          refine setLIntegral_mono (by fun_prop) fun ρ hρ => ?_
          have w401770 : 0 < ρ := hR.trans hρ
          rw [← ENNReal.ofReal_mul w401770.le, abs_of_pos w401770]
          apply ENNReal.ofReal_le_ofReal
          have hm : min (ρ / r) (R / ρ) ^ δ ≤ (R / ρ) ^ δ :=
            Real.rpow_le_rpow (le_min (div_nonneg w401770.le hr.le) (div_nonneg hR.le w401770.le))
              (min_le_right _ _) hδ.le
          rw [Real.div_rpow hR.le w401770.le] at hm
          have w013169 : 0 < ρ ^ δ := Real.rpow_pos_of_pos w401770 δ
          have he : ρ ^ (-δ - 1) = (ρ ^ δ)⁻¹ / ρ := by
            rw [Real.rpow_sub_one w401770.ne', Real.rpow_neg w401770.le]
          rw [he]
          calc ρ * (min (ρ / r) (R / ρ) ^ δ / ρ ^ 2) ≤ ρ * ((R ^ δ / ρ ^ δ) / ρ ^ 2) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm (by positivity)) w401770.le
            _ = _ := by field_simp
      _ = ENNReal.ofReal (∫ ρ in Set.Ioi R, R ^ δ * ρ ^ (-δ - 1)) := by
          rw [ofReal_integral_eq_lintegral_ofReal]
          · exact (integrableOn_Ioi_rpow_of_lt (by linarith) hR).const_mul _
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
            exact mul_nonneg (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg (hR.trans hρ).le _)
      _ = _ := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hR]
          congr 1
          have w272845 : 0 < R ^ δ := Real.rpow_pos_of_pos hR δ
          rw [show -δ - 1 + 1 = -δ by ring, Real.rpow_neg hR.le]
          field_simp
  have hq : 1 ≤ (R / r) ^ δ := Real.one_le_rpow ((one_le_div hr).2 hrR) hδ.le
  have hq' : 1 / δ ≤ (R / r) ^ δ / δ := div_le_div_of_nonneg_right hq hδ.le
  calc _ ≤ ENNReal.ofReal ((R / r) ^ δ / δ) + ENNReal.ofReal (1 / δ) := add_le_add h1 h2
    _ = ENNReal.ofReal ((R / r) ^ δ / δ + 1 / δ) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        rw [div_mul_eq_mul_div,
          show 2 * (R / r) ^ δ / δ = (R / r) ^ δ / δ + (R / r) ^ δ / δ by ring]
        linarith)

end w393149

theorem w393149 : w182625 := by
  intro δ hδ
  refine ⟨4 * Real.pi / δ, fun c r R hr hrR => ?_⟩
  have h1 :
      ∫⁻ T : ℂ, ENNReal.ofReal (min (‖T - c‖ / r) (R / ‖T - c‖) ^ δ / ‖T - c‖ ^ 2)
      = ∫⁻ T : ℂ, ENNReal.ofReal (min (‖T‖ / r) (R / ‖T‖) ^ δ / ‖T‖ ^ 2) :=
    MeasureTheory.lintegral_sub_right_eq_self
      (fun T : ℂ => ENNReal.ofReal (min (‖T‖ / r) (R / ‖T‖) ^ δ / ‖T‖ ^ 2)) c
  rw [h1, ← Complex.lintegral_comp_polarCoord_symm]
  simp only [Complex.norm_polarCoord_symm, smul_eq_mul]
  rw [polarCoord_target, MeasureTheory.Measure.volume_eq_prod,
    ← MeasureTheory.Measure.prod_restrict]
  have h2 := MeasureTheory.lintegral_prod_mul
    (μ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)))
    (ν := MeasureTheory.volume.restrict (Set.Ioo (-Real.pi) Real.pi))
    (f := fun ρ : ℝ => ENNReal.ofReal ρ *
      ENNReal.ofReal (min (|ρ| / r) (R / |ρ|) ^ δ / |ρ| ^ 2))
    (g := fun _ => 1) (by fun_prop) (by fun_prop)
  simp only [mul_one, one_mul, MeasureTheory.lintegral_const, MeasureTheory.Measure.restrict_apply
    MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo] at h2
  rw [h2]
  calc _ ≤ ENNReal.ofReal (2 / δ * (R / r) ^ δ) * ENNReal.ofReal (Real.pi - -Real.pi) :=
        by gcongr; exact w393149.w589745 hδ hr hrR
    _ = _ := by
        rw [← ENNReal.ofReal_mul (mul_nonneg (div_nonneg zero_le_two hδ.le)
          (Real.rpow_nonneg (div_nonneg (hr.le.trans hrR) hr.le) _))]
        congr 1
        ring

end w439130.w893729.w303889
