import P.M64888
import P.M96724

noncomputable section

namespace w439130.w893729.w303889.w324360

open Module w902588 IntermediateField NumberField w848704 v010040 Polynomial w618655
open w285463 (w588337 v624124 w486150 w338772)
open scoped Classical

theorem w927984 : w732184 := by
  refine ⟨fun p => 4 * Real.pi / p.val, (w733139.const _).w293518 w733139.id', fun δ hδ => ?_⟩
  refine ⟨4 * Real.pi / δ, rfl, fun c r R hr hrR => ?_⟩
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

end w439130.w893729.w303889.w324360
