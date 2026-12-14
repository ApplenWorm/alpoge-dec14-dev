module
public import P.M29024
public import P.M84783
public import P.M36440
public import P.M32731

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.w122692
open w357961 w357961.w080701 w357961.w560388

variable {p : ℕ} [Fact p.Prime]

theorem w922977 {f g : ℝ → ℝ≥0} {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ μ ∈ v383305 p, (f μ : ℝ) * g μ ≤ B) :
    w025060 p (w883580.v036057 p f) (w883580.v036057 p g) ≤ B * Real.log p := by
  haveI := w883580.v589840.w548934 (p := p)
  unfold w025060
  calc ∫ μ, ((w883580.v036057 p f μ : ℝ) * w883580.v036057 p g μ) ∂w099946 p ≤ ∫ _μ, B ∂w099946 p := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity) (integrable_const B)
          (Filter.Eventually.of_forall fun μ => ?_)
        simp only [w883580.v036057]
        by_cases h : μ ∈ v383305 p
        · simpa [Set.indicator_of_mem h] using hB μ h
        · simp [Set.indicator_of_notMem h, hB0]
    _ = B * Real.log p := by rw [integral_const, smul_eq_mul, w883580.v589840.w955577, mul_comm]

theorem w457041 {f g f' g' : ℝ → ℝ≥0} (h : ∀ μ ∈ v383305 p, f μ * g μ = f' μ * g' μ) :
    w025060 p (w883580.v036057 p f) (w883580.v036057 p g) = w025060 p (w883580.v036057 p f') (w883580.v036057 p g') := by
  unfold w025060
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [w883580.v036057]
  by_cases hμ : μ ∈ v383305 p
  · simp only [Set.indicator_of_mem hμ]; exact_mod_cast h μ hμ
  · simp [Set.indicator_of_notMem hμ]

theorem w456012 {f g h : ℝ → ℝ≥0} (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hg : Measurable g) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) (hh : Measurable h) (w513270 : ∃ B : ℝ≥0, ∀ μ, h μ ≤ B) :
    w025060 p (w883580.v036057 p (f + g)) (w883580.v036057 p h) = w025060 p (w883580.v036057 p f) (w883580.v036057 p h) + w025060 p (w883580.v036057 p g) (w883580.v036057 p h) := by
  unfold w025060
  rw [← integral_add (w883580.Cone.v817523 (Cone.w136054 hf hfb).1 (Cone.w136054 hh w513270).1)
    (w883580.Cone.v817523 (Cone.w136054 hg hgb).1 (Cone.w136054 hh w513270).1)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [w883580.v036057]
  by_cases hμ : μ ∈ v383305 p
  · simp [Set.indicator_of_mem hμ]; ring
  · simp [Set.indicator_of_notMem hμ]

end w883580.w122692
