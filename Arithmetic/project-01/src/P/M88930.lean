import P.M97223
import P.M10814
set_option autoImplicit false

open MvPolynomial

namespace w341306

theorem w176809 : w805434 → w896426 := by
  intro gb n d r p c θ e l hm
  obtain ⟨a, K, hK, h⟩ := w311857.w739387 (e.φ l)
  refine ⟨a * p, p.factorial * (√(2 / c) * K) ^ (2 * p), fun F ξ R hF hξ hR hb => ?_⟩
  have hp : 0 < K * R ^ a := by positivity
  have k := w311857.v233583 (p := p) (d := d) (fun v : Fin p → EuclideanSpace ℂ (Fin r × Fin r) => w923969 v)
    (fun v M => (gb p _ v).2.2.1 M) (fun v B => (gb p _ v).2.2.2 B) (θ F) (w276638 n d) (fun α hα => w311857.v957260 α hα)
    (val F (e.φ l)) (√(2 / c) * (K * R ^ a)) (by positivity) (fun η hη h1 => ?_) ξ hξ
  · refine k.trans (le_of_eq ?_)
    congr 1
    rw [← mul_assoc (√(2 / c)), mul_pow _ (R ^ a), ← pow_mul, mul_assoc (p.factorial : ℝ)]
    congr 3
    ring
  · by_cases hw : val F (e.φ l) = 0
    · rw [hw, norm_zero, zero_mul]; positivity
    · have hu : 0 < ‖val F (e.φ l)‖ := norm_pos_iff.2 hw
      have hs := hm.w301483 (fun s => F + s • η) η 0 0 (‖val F (e.φ l)‖ / (K * R ^ a))
        (fun α s _ => (w311857.v532100 F η α s).differentiableAt.differentiableWithinAt)
        (fun s hs => ⟨w311857.hom hF hη s, fun k _ φ x _ hx => ?_⟩) (Metric.mem_ball_self (div_pos hu hp))
        (fun α => w311857.v532100 F η α 0)
      · rw [zero_smul, add_zero] at hs
        exact w311857.v952775 hm.pos hu hp hs
      · have h0 : val (F + s • η) (e.φ l) ≠ 0 := by
          have := h (fun α => F.coeff α) (fun α => η.coeff α) R hR hb h1 s (mem_ball_zero_iff.1 hs)
          rw [← w311857.v010477] at this
          exact this
        exact w311857.v275329 (F + s • η) _ h0 _ (e.cert ℂ _ (w311857.hom hF hη s) l) k φ x hx

end w341306
