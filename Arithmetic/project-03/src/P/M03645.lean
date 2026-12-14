module
public import P.M55717

@[expose] public section

namespace w439130.w843312.w448691

namespace w989307

theorem w240755 {Ω Ω' e Δ Δ' : ℝ} (h : Ω + e ≤ Δ) (h' : Ω' + e ≤ Δ') (hΔ : 0 ≤ Δ) (w870431 : 0 ≤ Δ') :
    max 0 (Ω - Ω') ≤ Δ + Δ' - Ω' - e :=
  max_le (by linarith) (by linarith)

end w989307

theorem w019630 : w989307 := by
  intro W _ wt Ω Ω' e Δ Δ' A hwt _ w492681 h h' hΔ w870431 hA
  have hle : ∑ w, wt w * max 0 (Ω w - Ω' w) ≤ ∑ w, wt w * (Δ w + Δ' w - Ω' w - e w) :=
    Finset.sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left (w989307.w240755 (h w) (h' w) (hΔ w) (w870431 w)) (hwt w)
  have hsplit : ∑ w, wt w * (Δ w + Δ' w - Ω' w - e w) =
      ∑ w, wt w * Δ w + ∑ w, wt w * Δ' w - ∑ w, wt w * Ω' w - ∑ w, wt w * e w := by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

end w439130.w843312.w448691
