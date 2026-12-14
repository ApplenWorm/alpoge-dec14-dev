module
public import P.M04735
public import P.M29798

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace w883580
open w357961

theorem w337386 {p : ℕ} (w743437 : w357961.w560388.v383305 p = Set.Ioo 1 (p : ℝ)) {η l : ℝ} (hη : 0 < η)
    (w807206 : η ≤ 1 / 5) (hl : 2 ≤ l) (w159769 : 2 * l ≤ p) {w258151 : ℝ → ℝ≥0}
    (w911673 : ∀ μ ∈ Set.Ico 1 (p : ℝ), w258151 μ - w080701.v384309 η l = w080701.v034202 η l μ) (μ : ℝ) :
    v036057 p w258151 μ / l.toNNReal - (2 - η / 2).toNNReal = (η * w891696 η (μ / l)).toNNReal := by
  have w308160 : 0 < l := by linarith
  by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
  · have hc : v036057 p w258151 μ = w258151 μ := by
      unfold v036057
      rw [w743437, Set.indicator_of_mem hμ]
    rw [hc]
    have h := w911673 μ ⟨hμ.1.le, hμ.2⟩
    have hr := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    simp only [NNReal.coe_sub_def, w080701.v384309] at hr
    rw [w143927 hη w308160 μ, Real.coe_toNNReal _ (mul_nonneg w308160.le (by linarith) : (0 : ℝ) ≤ l * (2 - η / 2))] at hr
    apply NNReal.eq
    rw [NNReal.coe_sub_def, NNReal.coe_div, Real.coe_toNNReal _ w308160.le,
      Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ 2 - η / 2),
      Real.coe_toNNReal _ (mul_nonneg hη.le (w816795 hη _))]
    have e : (w258151 μ : ℝ) / l - (2 - η / 2) = ((w258151 μ : ℝ) - l * (2 - η / 2)) / l := by
      field_simp
    have e2 : max (((w258151 μ : ℝ) - l * (2 - η / 2)) / l) 0 = max ((w258151 μ : ℝ) - l * (2 - η / 2)) 0 / l := by
      rw [← max_div_div_right w308160.le, zero_div]
    rw [e, e2, hr]
    field_simp
  · have hc : v036057 p w258151 μ = 0 := by
      unfold v036057
      rw [w743437, Set.indicator_of_notMem hμ]
    rw [hc, zero_div, zero_tsub]
    have ht : w891696 η (μ / l) = 0 := by
      apply w219365
      simp only [Set.mem_Ioo, not_and_or, not_lt] at hμ
      rcases hμ with h | h
      · left
        rw [div_le_iff₀ w308160]
        nlinarith
      · right
        rw [le_div_iff₀ w308160]
        nlinarith
    rw [ht, mul_zero, Real.toNNReal_zero]

end w883580
