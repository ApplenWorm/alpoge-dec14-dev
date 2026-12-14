module
public import P.M44762
public import P.M04735
public import P.M84783
public import P.M51629
public import P.M49111

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.w812913
open w357961 w357961.w080701 w357961.w560388

variable {p : ℕ} [Fact p.Prime]

private theorem w003943 : MeasurableSet (v383305 p) :=
  (measurable_indicator_const_iff (1 : ℝ≥0)).1 (w925589 (p := p)).1.1

theorem w922977 {f g : ℝ → ℝ≥0} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ μ ∈ v383305 p, (f μ : ℝ) ≤ B)
    (hg : ∀ μ ∈ v383305 p, (g μ : ℝ) ≤ 1) : w025060 p (w883580.v036057 p f) (w883580.v036057 p g) ≤ B * Real.log p := by
  have := w883580.v589840.w548934 (p := p)
  have hc : ∫ _μ, B ∂w099946 p = B * Real.log p := by
    simp only [integral_const, smul_eq_mul, w883580.v589840.w955577]
    ring
  unfold w025060
  rw [← hc]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
    (integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ v383305 p
  · simp only [w883580.v036057, Set.indicator_of_mem hμ]
    have h1 := hf μ hμ
    have h2 := hg μ hμ
    have h3 := NNReal.coe_nonneg (f μ)
    have h4 := NNReal.coe_nonneg (g μ)
    nlinarith
  · simp [w883580.v036057, Set.indicator_of_notMem hμ, hB]

theorem w585520 {f g f' g' : ℝ → ℝ≥0} (h : ∀ μ ∈ v383305 p, (f μ : ℝ) * g μ = f' μ * g' μ) :
    w025060 p (w883580.v036057 p f) (w883580.v036057 p g) = w025060 p (w883580.v036057 p f') (w883580.v036057 p g') := by
  unfold w025060
  congr 1
  funext μ
  by_cases hμ : μ ∈ v383305 p
  · simp only [w883580.v036057, Set.indicator_of_mem hμ]
    exact h μ hμ
  · simp [w883580.v036057, Set.indicator_of_notMem hμ]

private theorem w277475 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) :
    Integrable (fun μ => ((w883580.v036057 p f μ : ℝ) * w883580.v036057 p g μ)) (w099946 p) := by
  have := w883580.v589840.w548934 (p := p)
  obtain ⟨w439279, hBf⟩ := hfb
  obtain ⟨w269095, hBg⟩ := hgb
  have hm : Measurable fun μ => ((w883580.v036057 p f μ : ℝ) * w883580.v036057 p g μ) :=
    ((hf.indicator w003943).coe_nnreal_real).mul
      ((hg.indicator w003943).coe_nnreal_real)
  refine Integrable.of_bound hm.aestronglyMeasurable ((w439279 : ℝ) * w269095) (Filter.Eventually.of_forall fun μ => ?_)
  have h1 : (w883580.v036057 p f μ : ℝ) ≤ w439279 := by
    by_cases hμ : μ ∈ v383305 p
    · simp only [w883580.v036057, Set.indicator_of_mem hμ]; exact_mod_cast hBf μ
    · simp [w883580.v036057, Set.indicator_of_notMem hμ]
  have h2 : (w883580.v036057 p g μ : ℝ) ≤ w269095 := by
    by_cases hμ : μ ∈ v383305 p
    · simp only [w883580.v036057, Set.indicator_of_mem hμ]; exact_mod_cast hBg μ
    · simp [w883580.v036057, Set.indicator_of_notMem hμ]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul h1 h2 (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)

private theorem w589730 {f f' g : ℝ → ℝ≥0} (hf : Measurable f) (hf' : Measurable f') (hg : Measurable g)
    (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) (w794815 : ∃ B : ℝ≥0, ∀ μ, f' μ ≤ B) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) :
    w025060 p (w883580.v036057 p (f + f')) (w883580.v036057 p g) =
      w025060 p (w883580.v036057 p f) (w883580.v036057 p g) + w025060 p (w883580.v036057 p f') (w883580.v036057 p g) := by
  unfold w025060
  rw [← integral_add (w277475 hf hg hfb hgb) (w277475 hf' hg w794815 hgb)]
  congr 1
  funext μ
  by_cases hμ : μ ∈ v383305 p
  · simp only [w883580.v036057, Set.indicator_of_mem hμ, Pi.add_apply, NNReal.coe_add]
    ring
  · simp [w883580.v036057, Set.indicator_of_notMem hμ]

private theorem w789969 (c : ℝ≥0) (f g : ℝ → ℝ≥0) :
    w025060 p (w883580.v036057 p (c • f)) (w883580.v036057 p g) = c * w025060 p (w883580.v036057 p f) (w883580.v036057 p g) := by
  unfold w025060
  rw [← integral_const_mul]
  congr 1
  funext μ
  by_cases hμ : μ ∈ v383305 p
  · simp only [w883580.v036057, Set.indicator_of_mem hμ, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    ring
  · simp [w883580.v036057, Set.indicator_of_notMem hμ]

end w883580.w812913
