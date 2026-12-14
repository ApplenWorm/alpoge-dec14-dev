module

public import P.M48366

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824.w147576

open w883580 w357961 w357961.w080701 w903466

theorem w284132 {Z : Type*} [MetricSpace Z] [w903466 Z] [v767560 Z] {u v z : Z} {A B C η δ : ℝ}
    (hu : w225675 u ^ 2 ≤ A + η) (w573381 : w225675 v ^ 2 ≤ B + η) (hz : w225675 z ^ 2 ≤ A + 2 * C + B + η)
    (huv : w530770 u v ≤ C + δ) (hzu : A + C - δ ≤ w530770 z u) (w525928 : C + B - δ ≤ w530770 z v) :
    dist (u ⊞₂ v) z ^ 2 ≤ 3 * η + 6 * δ := by
  have h1 := v758105 (u ⊞₂ v) z
  have h2 := w909958 u v
  have h3 := w828581 z u v
  rw [w044525 (u ⊞₂ v) z] at h1
  rw [h1, h2]
  linarith

theorem w446164 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : w081091 n a b = w081091 n b a := by
  unfold w081091
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  funext μ
  ring

theorem w227369 {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m, Measurable (a m)) (hb : ∀ m, Measurable (b m))
    (w350689 : ∀ m μ, a m μ ≤ 1) (hb1 : ∀ m μ, b m μ ≤ 1) {lo : ℝ} (hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo)
    (m : ℕ) : Integrable (fun μ : ℝ => (a m μ : ℝ) * b m μ / μ) (volume.restrict (Set.Ioi 0)) := by
  have hg : Integrable ((Set.Ioo (1 : ℝ) lo).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
    refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioo).restrict
    exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc (1 : ℝ) lo) =>
      (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  refine hg.mono' ?_ ?_
  · exact ((((ha m).coe_nnreal_real).mul ((hb m).coe_nnreal_real)).div measurable_id).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ0 : (0 : ℝ) < μ := hμ
    have hnn : 0 ≤ (a m μ : ℝ) * b m μ / μ := div_nonneg (mul_nonneg (a m μ).2 (b m μ).2) hμ0.le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    by_cases h : a m μ = 0
    · simp only [h, NNReal.coe_zero, zero_mul, zero_div]
      exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_of_lt (zero_lt_one.trans hx.1))) μ
    · rw [Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) lo from hs m μ h)]
      have w440422 : (a m μ : ℝ) ≤ 1 := by exact_mod_cast w350689 m μ
      have w489760 : (b m μ : ℝ) ≤ 1 := by exact_mod_cast hb1 m μ
      rw [div_eq_mul_inv]
      calc (a m μ : ℝ) * b m μ * μ⁻¹ ≤ 1 * 1 * μ⁻¹ := by
            gcongr
        _ = μ⁻¹ := by ring

theorem w629337 (n : ℕ) (a b c : ℕ → ℝ → ℝ≥0)
    (hb : ∀ m, Integrable (fun μ : ℝ => (a m μ : ℝ) * b m μ / μ) (volume.restrict (Set.Ioi 0)))
    (hc : ∀ m, Integrable (fun μ : ℝ => (a m μ : ℝ) * c m μ / μ) (volume.restrict (Set.Ioi 0))) :
    w081091 n a (b + c) = w081091 n a b + w081091 n a c := by
  unfold w081091
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_add (hb m) (hc m)]
  congr 1
  funext μ
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

end w920300.w648824.w147576
