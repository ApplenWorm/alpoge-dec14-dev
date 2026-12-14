module
public import P.M14348

@[expose] public section

noncomputable section
namespace w883580.v088177

open MeasureTheory Set
open scoped ENNReal

theorem w293608 {m : ℝ} (hm : 0 < m) (μ : ℝ) : Measurable fun c : ℝ => depth m c μ :=
  (w818531 hm μ).measurable

end w883580.v088177
