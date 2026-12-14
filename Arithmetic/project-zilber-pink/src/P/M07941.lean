module

public import P.M24095

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology
open w883580.w491361

theorem w218206 {f : ℝ → ℂ} {σ₀ : ℝ}
    (hint : ∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun t : ℝ => f t * Complex.exp (-(σ : ℂ) * t)) (Set.Ioi 0)) :
    AnalyticOnNhd ℂ (fun s : ℂ => ∫ t in Set.Ioi (0 : ℝ), f t * Complex.exp (-s * t))
      {s : ℂ | σ₀ < s.re} :=
  (w945255 hint).analyticOnNhd (w261724 σ₀)

end w883580
