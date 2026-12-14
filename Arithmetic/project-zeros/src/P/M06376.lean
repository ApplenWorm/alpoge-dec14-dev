module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Analytic.Order

@[expose] public section

namespace w920300.w166495

theorem w782951 (f g : ℂ → ℂ) (c : ℂ) (n : ℕ) (ρ : Fin n → ℂ) (M : ℝ)
    (hg : Differentiable ℂ g) (hρ : ∀ i, ‖ρ i - c‖ ≤ 7 / 4)
    (hfg : ∀ z, f z = (∏ i, (z - ρ i)) * g z) (hc : f c ≠ 0)
    (hM : ∀ z, ‖z - c‖ ≤ 15 / 8 → ‖f z‖ ≤ M * ‖f c‖) :
    (n : ℝ) * Real.log (15 / 14) ≤ Real.log M := by
  have hbl : ∀ w a : ℂ, ‖w‖ = 15 / 8 →
      ‖(15 / 8 : ℂ) ^ 2 - (starRingEnd ℂ) a * w‖ = 15 / 8 * ‖w - a‖ := by
    intro w a hw
    have h1 : (15 / 8 : ℂ) ^ 2 - (starRingEnd ℂ) a * w = w * (starRingEnd ℂ) (w - a) := by
      rw [map_sub, mul_sub, Complex.mul_conj', hw]
      push_cast
      ring
    rw [h1, norm_mul, Complex.norm_conj, hw]
  set F : ℂ → ℂ := fun z => g z * ∏ i, (((15 / 8 : ℂ) ^ 2 - (starRingEnd ℂ) (ρ i - c) * (z - c)) /
      (15 / 8 : ℂ)) with hF
  have w995398 : Differentiable ℂ F := by
    rw [hF]
    fun_prop
  have hFs : ∀ z, ‖z - c‖ = 15 / 8 → ‖F z‖ = ‖f z‖ := by
    intro z hz
    rw [hF, hfg, norm_mul, norm_mul, norm_prod, norm_prod, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [norm_div, hbl _ _ hz, show z - c - (ρ i - c) = z - ρ i by ring]
    norm_num
  have hmax : ‖F c‖ ≤ M * ‖f c‖ := by
    have hfr : frontier (Metric.ball c (15 / 8 : ℝ)) = Metric.sphere c (15 / 8) :=
      frontier_ball c (by norm_num)
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      w995398.diffContOnCl (fun z hz => ?_) (subset_closure (Metric.mem_ball_self (show (0 : ℝ) < 15 / 8 by norm_num)))
    rw [hfr, mem_sphere_iff_norm] at hz
    rw [hFs z hz]
    exact hM z hz.le
  have hFc : ‖F c‖ = ‖g c‖ * (15 / 8) ^ n := by
    simp only [hF, sub_self, mul_zero, sub_zero, norm_mul, norm_div, norm_pow,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have w783857 : g c ≠ 0 := by
    intro h0
    apply hc
    rw [hfg, h0, mul_zero]
  have hfc : ‖f c‖ ≤ (7 / 4) ^ n * ‖g c‖ := by
    rw [hfg, norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc ∏ i, ‖c - ρ i‖ ≤ ∏ _i : Fin n, (7 / 4 : ℝ) :=
          Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => by rw [norm_sub_rev]; exact hρ i)
      _ = (7 / 4) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have w453817 : 0 < ‖g c‖ := norm_pos_iff.mpr w783857
  have w196661 : 0 ≤ M := by
    by_contra hneg
    have h4 : M * ‖f c‖ < 0 := mul_neg_of_neg_of_pos (not_le.mp hneg) (norm_pos_iff.mpr hc)
    linarith [hmax.trans' (norm_nonneg _)]
  have w036682 : (15 / 8 : ℝ) ^ n ≤ M * (7 / 4) ^ n := by
    have h2 : ‖g c‖ * (15 / 8) ^ n ≤ ‖g c‖ * (M * (7 / 4) ^ n) := by
      rw [← hFc]
      calc ‖F c‖ ≤ M * ‖f c‖ := hmax
        _ ≤ M * ((7 / 4) ^ n * ‖g c‖) := mul_le_mul_of_nonneg_left hfc w196661
        _ = ‖g c‖ * (M * (7 / 4) ^ n) := by ring
    exact le_of_mul_le_mul_left h2 w453817
  have w462571 : (15 / 14 : ℝ) ^ n ≤ M := by
    have w388520 : (0 : ℝ) < (7 / 4) ^ n := by positivity
    have : (15 / 14 : ℝ) ^ n = (15 / 8) ^ n / (7 / 4) ^ n := by
      rw [← div_pow]; norm_num
    rw [this, div_le_iff₀ w388520]
    exact w036682
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) w462571

end w920300.w166495
