import P.M25148
import P.M54694

set_option autoImplicit false

noncomputable section
namespace w810138.v028199
open Filter Topology w211692.B w211692.B.w525273

theorem w839208 {K : ℕ} {N : Type} (b : N → ℂ) (hb : Summable fun n => ‖b n‖)
    (z : N → Σ n : ℕ, (Fin n → Fin K)) (q : Fin K → ℂ) (hq : ‖q‖ < 1) :
    AnalyticAt ℂ (fun x : Fin K → ℂ => ∑' n, b n * ∏ k, x ((z n).2 k)) q := by
  let c : (Σ n : ℕ, (Fin n → Fin K)) → ℂ := fun w => ∑' n : ↥(z ⁻¹' {w}), b n
  have hc : Summable (fun w : (Σ n : ℕ, (Fin n → Fin K)) => ‖c w‖ * ((1 : NNReal) : ℝ) ^ w.1) := by
    refine Summable.of_nonneg_of_le (fun w => by positivity) (fun w => ?_)
      (hb.hasSum.tsum_fiberwise z).summable
    simp only [NNReal.coe_one, one_pow, mul_one]
    exact norm_tsum_le_tsum_norm (hb.subtype _)
  have hr := w890451 c 1 hc
  have hpos : 0 < (w803018 c).radius := lt_of_lt_of_le (by simp) hr
  have han : AnalyticAt ℂ (w803018 c).sum q := by
    refine ((w803018 c).hasFPowerSeriesOnBall hpos).analyticAt_of_mem ?_
    refine lt_of_lt_of_le ?_ hr
    rw [edist_zero_right, ← ofReal_norm, ENNReal.coe_one]
    exact ENNReal.ofReal_lt_one.2 hq
  refine han.congr ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hq)] with x hx
  have hx1 : ∀ i, ‖x i‖ ≤ 1 := fun i => (norm_le_pi_norm x i).trans (mem_ball_zero_iff.1 hx).le
  have hs : Summable fun n => b n * ∏ k, x ((z n).2 k) := by
    refine Summable.of_norm_bounded hb fun n => ?_
    rw [norm_mul, norm_prod]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    calc ∏ k, ‖x ((z n).2 k)‖ ≤ ∏ _k : Fin (z n).1, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => hx1 _
      _ = 1 := by simp
  have h1 := hs.hasSum.tsum_fiberwise z
  have h2 : (fun w : (Σ n : ℕ, (Fin n → Fin K)) =>
      ∑' n : ↥(z ⁻¹' {w}), b n * ∏ k, x ((z n).2 k)) = fun w => c w * ∏ k, x (w.2 k) := by
    funext w
    rw [← tsum_mul_right]
    refine tsum_congr fun n => ?_
    have hn : z n = w := n.2
    rw [hn]
  rw [h2] at h1
  have h3 := h1.sigma (fun n => hasSum_fintype _)
  rw [← h3.tsum_eq]
  exact tsum_congr fun n => w895281 c n x

theorem w049422 : w787185 := by
  intro K N a α r q hq hs
  have hr : ∀ j, 0 < r j := fun j => lt_of_le_of_lt (norm_nonneg _) (hq j)
  let z : N → Σ n : ℕ, (Fin n → Fin K) := fun n => w358070 (Finsupp.equivFunOnFinite.symm (α n))
  have hz : ∀ n (x : Fin K → ℂ), ∏ k, x ((z n).2 k) = ∏ j, x j ^ α n j := by
    intro n x
    rw [← w263523, w542323]
    simp [w595827]
  have h1 := w839208 (fun n => a n * ∏ j, (r j : ℂ) ^ α n j) (hs.congr fun n => by
    simp only [norm_mul, norm_prod, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hr _)]) z (fun j => q j / r j) (by
    rw [pi_norm_lt_iff one_pos]
    intro j
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr j), div_lt_one (hr j)]
    exact hq j)
  have h2 : AnalyticAt ℂ (fun (x : Fin K → ℂ) j => x j / r j) q := by
    refine AnalyticAt.pi fun j => ?_
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin K => ℂ) j).analyticAt q).mul
      analyticAt_const
  have h3 := AnalyticAt.comp (f := fun (x : Fin K → ℂ) j => x j / r j) (x := q) h1 h2
  refine h3.congr (Eventually.of_forall fun x => ?_)
  refine tsum_congr fun n => ?_
  rw [hz n (fun j => x j / r j), mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  have : (r j : ℂ) ≠ 0 := by exact_mod_cast (hr j).ne'
  rw [← mul_pow]
  congr 1
  field_simp

end w810138.v028199
