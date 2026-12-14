import Mathlib
import P.M33870
import P.M62015
import P.M67446
import P.M40338
import P.M21178
import P.M73716

namespace v648205
namespace Core
namespace v359570

open Complex Filter Topology MeasureTheory

theorem w985565 (x : ℝ) (hx : 2 ≤ x) : ∫ t : ℝ, w262424 x (2 + t * I) = 0 := by
  have h := w489249 x hx 1 one_pos
  simp only [ofReal_one, one_cpow, one_mul] at h
  rw [h]
  simp [w168869]

theorem w307097 (x : ℝ) (hx : 2 ≤ x) (ρ : ℂ) (hρ : ρ.re < 2) :
    Integrable (fun t : ℝ => w262424 x (2 + t * I) / (2 + t * I - ρ)) := by
  have hδ : 0 < 2 - ρ.re := by linarith
  have w713276 : ∀ t : ℝ, 2 - ρ.re ≤ ‖2 + t * I - ρ‖ := by
    intro t
    have h := Complex.re_le_norm (2 + t * I - ρ)
    simpa using h
  have w183632 : ∀ t : ℝ, 2 + t * I - ρ ≠ 0 := by
    intro t h
    have := w713276 t
    rw [h, norm_zero] at this
    linarith
  refine ((w199427 x hx).norm.div_const (2 - ρ.re)).mono' ?_ ?_
  · simp_rw [div_eq_mul_inv]
    exact (w199427 x hx).aestronglyMeasurable.mul
      ((Continuous.inv₀ (by fun_prop) w183632).aestronglyMeasurable)
  · refine Filter.Eventually.of_forall (fun t => ?_)
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hδ (w713276 t)

private lemma w367824 (ρ : ℂ) (t : ℝ) : (ρ - (2 + t * I) - 1).re = ρ.re - 3 := by
  simp
  ring

private lemma w633386 (ρ : ℂ) (hρ : ρ.re < 2) (t : ℝ) :
    ∫ u in Set.Ioi (1 : ℝ), (u : ℂ) ^ (ρ - (2 + t * I) - 1) = 1 / (2 + t * I - ρ) := by
  rw [integral_Ioi_cpow_of_lt (by rw [w367824]; linarith) one_pos]
  rw [show ρ - (2 + t * I) - 1 + 1 = -(2 + t * I - ρ) by ring]
  simp only [ofReal_one, one_cpow]
  rw [neg_div, ← div_neg]
  ring

theorem w979962 (x : ℝ) (hx : 2 ≤ x) (ρ : ℂ) (hρ : ρ.re < 2) :
    ∫ t : ℝ, w262424 x (2 + t * I) / (2 + t * I - ρ) = 2 * Real.pi * w262424 x ρ := by
  have hint : Integrable (Function.uncurry fun (t u : ℝ) =>
      w262424 x (2 + t * I) * (u : ℂ) ^ (ρ - (2 + t * I) - 1))
      ((volume : Measure ℝ).prod (volume.restrict (Set.Ioi (1 : ℝ)))) := by
    have hg : Integrable (fun t : ℝ => ‖w262424 x (2 + t * I)‖) := (w199427 x hx).norm
    have hh : Integrable (fun u : ℝ => u ^ (ρ.re - 3)) (volume.restrict (Set.Ioi (1 : ℝ))) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    refine (hg.mul_prod hh).mono' ?_ ?_
    · have h1 : AEStronglyMeasurable (fun z : ℝ × ℝ => w262424 x (2 + z.1 * I))
          ((volume : Measure ℝ).prod (volume.restrict (Set.Ioi (1 : ℝ)))) :=
        (w199427 x hx).aestronglyMeasurable.comp_fst
      have h2 : Measurable (fun z : ℝ × ℝ => (z.2 : ℂ) ^ (ρ - (2 + z.1 * I) - 1)) := by
        fun_prop
      exact h1.mul h2.aestronglyMeasurable
    · have hae : ∀ᵐ z ∂((volume : Measure ℝ).prod (volume.restrict (Set.Ioi (1 : ℝ)))),
          z.2 ∈ Set.Ioi (1 : ℝ) :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [hae] with z hz
      have w333658 : (0 : ℝ) < z.2 := lt_trans one_pos hz
      show ‖w262424 x (2 + z.1 * I) * (z.2 : ℂ) ^ (ρ - (2 + z.1 * I) - 1)‖ ≤
        ‖w262424 x (2 + z.1 * I)‖ * z.2 ^ (ρ.re - 3)
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos w333658, w367824]
  have w586911 : (∫ t : ℝ, w262424 x (2 + t * I) / (2 + t * I - ρ)) =
      ∫ t : ℝ, ∫ u in Set.Ioi (1 : ℝ), w262424 x (2 + t * I) * (u : ℂ) ^ (ρ - (2 + t * I) - 1) := by
    congr 1
    ext t
    rw [integral_const_mul, w633386 ρ hρ t, mul_one_div]
  have w651658 : ∀ u ∈ Set.Ioi (1 : ℝ),
      (∫ t : ℝ, w262424 x (2 + t * I) * (u : ℂ) ^ (ρ - (2 + t * I) - 1)) =
        2 * Real.pi * ((w168869 x u : ℂ) * (u : ℂ) ^ (ρ - 1)) := by
    intro u hu
    have w752010 : (0 : ℝ) < u := lt_trans one_pos hu
    have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast w752010.ne'
    have w990265 : ∀ t : ℝ, w262424 x (2 + t * I) * (u : ℂ) ^ (ρ - (2 + t * I) - 1) =
        (u : ℂ) ^ (ρ - 1) * ((u : ℂ) ^ (-(2 + t * I)) * w262424 x (2 + t * I)) := by
      intro t
      rw [show ρ - (2 + t * I) - 1 = (ρ - 1) + -(2 + t * I) by ring, cpow_add _ _ hu0]
      ring
    simp_rw [w990265]
    rw [integral_const_mul, w489249 x hx u w752010]
    ring
  have hW : ∀ u ∈ Set.Ioi (1 : ℝ) \ Set.Ioc 1 x, (w168869 x u : ℂ) * (u : ℂ) ^ (ρ - 1) = 0 := by
    intro u ⟨hu1, hu2⟩
    have w960908 : x < u := by
      by_contra h
      exact hu2 ⟨hu1, not_lt.mp h⟩
    have : w168869 x u = 0 := by
      unfold w168869
      split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; simp only [Set.mem_Ioi] at hu1; linarith)
    simp [this]
  rw [w586911, integral_integral_swap hint, setIntegral_congr_fun measurableSet_Ioi w651658,
    integral_const_mul,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self hW,
    w262424, intervalIntegral.integral_of_le (by linarith)]

end v359570
end Core
end v648205
