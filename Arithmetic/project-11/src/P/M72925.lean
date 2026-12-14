import P.M66795

namespace w403962.w300987

theorem w308184 (T : w439130.w673368) (Q : ℕ) (J : ℝ) (q : ℕ)
    (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ) (hT : T.v855993) (w513829 : 0 < J)
    (hV : w439130.E.w077423 T Q J q y e) (r : w439130.v922959 T.ι T.V) (hr : r ∈ T.rules)
    (f : w439130.w793557 T.ι T.V) (hf : f ∈ r.pl) :
    0 ≤ w439130.v023688 (y r.z f.ϖ) / J ∧ w439130.v023688 (y r.z f.ϖ) / J ≤ 1 := by
  have w159769 : 0 ≤ w439130.v023688 (y r.z f.ϖ) := Real.log_nonneg (le_max_left _ _)
  have w225198 := ((hV.w031609 r hr).1 f hf).2.2
  have hτ := (hT.tau f.ϖ).2
  have hk : (0 : ℝ) ≤ 1 / T.k := by positivity
  refine ⟨div_nonneg w159769 w513829.le, (div_le_one w513829).2 ?_⟩
  nlinarith

end w403962.w300987
