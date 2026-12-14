module

public import P.M53389

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w357961.w080701 w903466 w904492

theorem w011679 (hW : w356041) {p : ℕ} {γ : ℝ → ℝ≥0} (hs : ∀ μ, γ μ ≠ 0 → 1 < μ ∧ μ < p) :
    v036057 p γ = γ := by
  funext μ
  unfold v036057
  rw [hW.1 p]
  by_cases hμ : μ ∈ Set.Ioo (1 : ℝ) p
  · exact Set.indicator_of_mem hμ γ
  · rw [Set.indicator_of_notMem hμ]
    by_contra h
    exact hμ (hs μ (Ne.symm h))

theorem w899321 {p : ℕ} [Fact p.Prime] (g : ℝ → ℝ) :
    ∫ μ, g μ ∂w080701.w099946 p = ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * g μ := by
  have hm : w080701.w099946 p = (MeasureTheory.volume.restrict (Set.Ico (1 : ℝ) p)).withDensity
      (fun μ => ((Real.toNNReal μ⁻¹ : ℝ≥0) : ENNReal)) := rfl
  rw [hm, integral_withDensity_eq_integral_smul (f := fun μ : ℝ => Real.toNNReal μ⁻¹)
    (measurable_real_toNNReal.comp measurable_inv)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ico fun μ hμ => ?_
  have hμ0 : 0 ≤ μ⁻¹ := inv_nonneg.2 (zero_le_one.trans hμ.1)
  simp [NNReal.smul_def, Real.coe_toNNReal _ hμ0]

theorem w223508 {p : ℕ} {f : ℝ → ℝ} (hf : ∀ μ, μ ∉ Set.Ioo (1 : ℝ) p → f μ = 0) :
    ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * f μ = ∫ μ in Set.Ioi (0 : ℝ), f μ / μ := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ico,
    ← MeasureTheory.integral_indicator measurableSet_Ioi]
  congr 1
  funext μ
  by_cases hμ : μ ∈ Set.Ioo (1 : ℝ) p
  · rw [Set.indicator_of_mem (Set.Ioo_subset_Ico_self hμ),
      Set.indicator_of_mem (show μ ∈ Set.Ioi (0 : ℝ) from lt_trans one_pos hμ.1), div_eq_inv_mul]
  · simp only [Set.indicator, hf μ hμ, mul_zero, zero_div, ite_self]

theorem w468748 {p : ℕ} {f : ℝ → ℝ} (hf : ∀ μ, μ ∉ Set.Ioo (1 : ℝ) p → f μ = 0) :
    ∫ μ in Set.Ioo (1 : ℝ) p, f μ = ∫ μ in Set.Ioi (0 : ℝ), f μ := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioo,
    ← MeasureTheory.integral_indicator measurableSet_Ioi]
  congr 1
  funext μ
  by_cases hμ : μ ∈ Set.Ioo (1 : ℝ) p
  · rw [Set.indicator_of_mem hμ, Set.indicator_of_mem (show μ ∈ Set.Ioi (0 : ℝ) from lt_trans one_pos hμ.1)]
  · simp only [Set.indicator, hf μ hμ, ite_self]

theorem w823429 (hW : w356041) {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ]
    (b : σ → ℕ → ℝ → ℝ≥0) (hb : ∀ α, w849085 n (b α)) (hs : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p) :
    w341241 p n b = w808611 n b ∧ w659544 p n b = w501510 n b := by
  have hc : ∀ α m, v036057 p (b α m) = b α m := fun α m => w011679 hW (hs α m)
  have hz : ∀ α m μ, μ ∉ Set.Ioo (1 : ℝ) p → b α m μ = 0 := by
    intro α m μ hμ
    by_contra h
    exact hμ (hs α m μ h)
  refine ⟨?_, ?_⟩
  · unfold w341241 w808611 Cone.v376252 w081091
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun m _ => ?_
    rw [hc, w357961.w560388.w025060, w899321]
    refine w223508 fun μ hμ => ?_
    simp [hz α m μ hμ]
  · unfold w659544 w501510 Cone.v296260 w604244
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun m _ => ?_
    rw [hc, w357961.w560388.w254600, w899321]
    refine w223508 fun μ hμ => ?_
    simp [hz α m μ hμ]

theorem w564821 (hW : w356041) {p n : ℕ} [Fact p.Prime] (a c : ℕ → ℝ → ℝ≥0) (ha : w849085 n a)
    (hc : w849085 n c) (w994966 : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < p) (hcs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < p) :
    w517651 p n a c = w217650 n a c := by
  unfold w517651 w217650
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hW.1 p]
  refine w468748 fun μ hμ => ?_
  have h1 : a m μ = 0 := by
    by_contra h
    exact hμ (w994966 m μ h)
  have h2 : c m μ = 0 := by
    by_contra h
    exact hμ (hcs m μ h)
  simp [h1, h2]

end w883580
