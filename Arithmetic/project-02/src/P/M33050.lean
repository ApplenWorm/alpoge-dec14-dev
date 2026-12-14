import Mathlib

open MeasureTheory Filter Topology Asymptotics

namespace w439130.w705092.w494574.v287062.v527048.w554900

theorem w785152 (a : ℂ) : LocallyIntegrable fun T : ℂ => (T - a)⁻¹ := by
  have h : LocallyIntegrable fun T : ℂ => T⁻¹ :=
    locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by simp) (by simp)
      (.of_forall fun T => by simp [Real.rpow_neg_one]) measurable_inv.aestronglyMeasurable
  rw [← map_sub_right_eq_self volume a] at h
  exact (locallyIntegrable_map_homeomorph (Homeomorph.subRight a)).1 h

theorem w489392 (k : ℕ) : Integrable fun T : ℂ => T ^ k / (T ^ (k + 3) + 1) := by
  have hm : AEStronglyMeasurable (fun T : ℂ => T ^ k / (T ^ (k + 3) + 1)) volume :=
    Measurable.aestronglyMeasurable (by fun_prop)
  refine LocallyIntegrable.integrable_of_isBigO_cocompact (fun a => ?_) (.of_bound 16 ?_)
    ((integrable_one_add_norm (E := ℂ) (r := (3 : ℕ)) (by norm_num)).integrableAtFilter _)
  · by_cases ha : a ^ (k + 3) + 1 = 0
    · have ha0 : a ≠ 0 := fun h => by simp [h] at ha
      have hc : ContinuousAt (fun T : ℂ => T ^ k / ∑ i ∈ Finset.range (k + 3), T ^ i * a ^ (k + 3 - 1 - i)) a :=
        .div (by fun_prop) (by fun_prop) (by
          rw [geom_sum₂_self]
          exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (pow_ne_zero _ ha0))
      refine IsBigO.integrableAtFilter ?_ hm.stronglyMeasurableAtFilter (w785152 a a)
      refine ((hc.tendsto.isBigO_one ℂ).mul (isBigO_refl (fun T : ℂ => (T - a)⁻¹) _)).congr (fun T => ?_) (by simp)
      rw [← div_eq_mul_inv, div_div, geom_sum₂_mul, eq_neg_of_add_eq_zero_left ha, sub_neg_eq_add]
    · have hc : ContinuousAt (fun T : ℂ => T ^ k / (T ^ (k + 3) + 1)) a := .div (by fun_prop) (by fun_prop) ha
      exact (hc.tendsto.isBigO_one ℂ).integrableAtFilter hm.stronglyMeasurableAtFilter (locallyIntegrable_const 1 a)
  · filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_ge_atTop 2] with T hT
    have h₁ : ‖T‖ ^ k * ‖T‖ ^ 3 ≤ ‖T ^ (k + 3) + 1‖ + 1 := by
      simpa [pow_add] using norm_sub_le (T ^ (k + 3) + 1) 1
    have h₂ : 1 ≤ ‖T‖ ^ k := one_le_pow₀ (by linarith)
    have h₃ : 2 ^ 3 ≤ ‖T‖ ^ 3 := pow_le_pow_left₀ zero_le_two hT 3
    have h₄ : (1 + ‖T‖) ^ 3 ≤ (2 * ‖T‖) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    have h₅ : 1 * 2 ^ 3 ≤ ‖T‖ ^ k * ‖T‖ ^ 3 := mul_le_mul h₂ h₃ (by norm_num) (by positivity)
    have h₆ := mul_le_mul_of_nonneg_left h₄ (zero_le_one.trans h₂)
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, Real.norm_of_nonneg (by positivity), norm_div, norm_pow,
      ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by positivity)]
    linarith

end w439130.w705092.w494574.v287062.v527048.w554900
