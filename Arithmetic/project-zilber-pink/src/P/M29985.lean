module
public import P.M77087
public import P.M52070
public import P.M06631

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace w883580.w827800
open w357961 w357961.w080701

theorem w858781 (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : w734125 k f μ ≤ f μ :=
  max_le tsub_le_self (half_le_self (f μ).2)

theorem w625221 (k : ℕ) {f : ℝ → ℝ≥0} (hf : Measurable f) : Measurable (w734125 k f) := by
  have hc : Continuous fun q : ℝ≥0 × ℝ => max (q.1 - Real.toNNReal q.2 / k) (q.1 / 2) := by fun_prop
  exact hc.measurable.comp (hf.prodMk measurable_id)

variable {p : ℕ} [Fact p.Prime]

theorem w266941 (k : ℕ) {f : ℝ → ℝ≥0} (hf : w485894 p f) : w485894 p (w734125 k f) := by
  refine ⟨w625221 k hf.1, ?_⟩
  obtain ⟨C, hC⟩ := hf.2
  exact ⟨C, by rintro _ ⟨μ, hμ, rfl⟩; exact (w858781 k f μ).trans (hC ⟨μ, hμ, rfl⟩)⟩

theorem w295321 (k : ℕ) {f : ℝ → ℝ≥0} (hf : w485894 p f) : w485894 p (f - w734125 k f) :=
  hf.v121055 (w625221 k hf.1)

theorem w780092 (k : ℕ) (f : ℝ → ℝ≥0) {μ : ℝ} (hμ : 0 < μ) :
    (k : ℝ) ^ 2 * (((f μ : ℝ) - w734125 k f μ) * (2 * (w734125 k f μ : ℝ) - f μ)) =
      k * (μ * (2 * (w734125 k f μ : ℝ) - f μ)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have key : 2 * (w734125 k f μ : ℝ) - f μ = 0 ∨ (f μ : ℝ) - w734125 k f μ = μ / k := by
    unfold w734125
    rcases le_total (f μ - Real.toNNReal μ / k) (f μ / 2) with h | h
    · left
      rw [max_eq_right h]
      push_cast
      ring
    · rw [max_eq_left h]
      by_cases hle : Real.toNNReal μ / k ≤ f μ
      · right
        rw [NNReal.coe_sub hle]
        push_cast [Real.coe_toNNReal _ hμ.le]
        ring
      · left
        have h0 : f μ - Real.toNNReal μ / k = 0 := tsub_eq_zero_of_le (le_of_not_ge hle)
        rw [h0] at h ⊢
        have w029106 : f μ = 0 := by
          have : f μ / 2 = 0 := le_antisymm h (by positivity)
          simpa using this
        simp [w029106]
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  rcases key with h | h
  · rw [h]
    ring
  · rw [h]
    field_simp

theorem w745729 (g : ℝ → ℝ) :
    ∫ μ, g μ ∂w099946 p = ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * g μ := by
  have hm : w099946 p = (volume.restrict (Set.Ico (1 : ℝ) p)).withDensity
      (fun μ => ((Real.toNNReal μ⁻¹ : ℝ≥0) : ENNReal)) := rfl
  rw [hm, integral_withDensity_eq_integral_smul (f := fun μ : ℝ => Real.toNNReal μ⁻¹)
    (by exact measurable_real_toNNReal.comp measurable_inv)]
  refine setIntegral_congr_fun measurableSet_Ico fun μ hμ => ?_
  have hμ0 : 0 ≤ μ⁻¹ := inv_nonneg.2 (zero_le_one.trans hμ.1)
  simp [NNReal.smul_def, Real.coe_toNNReal _ hμ0]

theorem w828306 (k : ℕ) {f : ℝ → ℝ≥0} (hf : w485894 p f) :
    (k : ℝ) * ((k : ℝ) * ∫ μ, (f μ : ℝ) * w734125 k f μ ∂w099946 p) -
        (k : ℝ) ^ 2 * (∫ μ, (w734125 k f μ : ℝ) ^ 2 ∂w099946 p + ∫ μ, ((f - w734125 k f) μ : ℝ) ^ 2 ∂w099946 p) =
      k * ∫ μ in Set.Ico (1 : ℝ) p, (2 * (w734125 k f μ : ℝ) - f μ) := by
  have he := w266941 k hf
  have hr := w295321 k hf
  have h0 := w357961.w560388.w478601.w388431 (p := p)
  have w674330 : Integrable (fun μ => (f μ : ℝ) * w734125 k f μ) (w099946 p) := w714229.v154376 hf he h0
  have w399631 : Integrable (fun μ => (w734125 k f μ : ℝ) ^ 2) (w099946 p) := by
    simpa [sq] using w714229.v154376 he he h0
  have w514551 : Integrable (fun μ => ((f - w734125 k f) μ : ℝ) ^ 2) (w099946 p) := by
    simpa [sq] using w714229.v154376 hr hr h0
  rw [← integral_add w399631 w514551, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  have w630743 : Integrable (fun a => (k : ℝ) * ((k : ℝ) * ((f a : ℝ) * w734125 k f a))) (w099946 p) :=
    (w674330.const_mul _).const_mul _
  have w367541 : Integrable (fun a => (k : ℝ) ^ 2 * ((w734125 k f a : ℝ) ^ 2 + ((f - w734125 k f) a : ℝ) ^ 2))
      (w099946 p) := (w399631.add w514551).const_mul _
  rw [← integral_sub w630743 w367541, w745729, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ico fun μ hμ => ?_
  have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
  have hsub : ((f - w734125 k f) μ : ℝ) = f μ - w734125 k f μ := by
    rw [Pi.sub_apply, NNReal.coe_sub (w858781 k f μ)]
  simp only [hsub]
  have w759487 := w780092 k f hμ0
  field_simp
  linear_combination w759487

end w883580.w827800
