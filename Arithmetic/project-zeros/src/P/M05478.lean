module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Analytic.Order

@[expose] public section

namespace w920300.w166495

theorem w774694 (f g : ℂ → ℂ) (c : ℂ) (n : ℕ) (ρ : Fin n → ℂ) (M : ℝ)
    (hg : Differentiable ℂ g) (hρ : ∀ i, ‖ρ i - c‖ ≤ 7 / 4)
    (hfg : ∀ z, f z = (∏ i, (z - ρ i)) * g z) (hc : f c ≠ 0)
    (hM : ∀ z, ‖z - c‖ ≤ 15 / 8 → ‖f z‖ ≤ M * ‖f c‖) :
    ∀ z, ‖z - c‖ ≤ 7 / 4 → ‖g z‖ ≤ M * 14 ^ n * ‖g c‖ := by
  intro z hz
  have hfc : 0 < ‖f c‖ := norm_pos_iff.mpr hc
  have hM1 : 1 ≤ M := by
    have h := hM c (by rw [sub_self, norm_zero]; norm_num)
    nlinarith
  have w825584 : ∀ w ∈ Metric.sphere c (15 / 8), ‖g w‖ ≤ M * ‖f c‖ * 8 ^ n := by
    intro w hw
    rw [mem_sphere_iff_norm] at hw
    have hfac : ∀ i, 1 / 8 ≤ ‖w - ρ i‖ := fun i => by
      have h := norm_sub_norm_le (w - c) (ρ i - c)
      rw [sub_sub_sub_cancel_right] at h
      linarith [hρ i]
    have w728137 : (1 / 8 : ℝ) ^ n ≤ ‖∏ i, (w - ρ i)‖ := by
      rw [norm_prod]
      calc (1 / 8 : ℝ) ^ n = ∏ _i : Fin n, (1 / 8 : ℝ) := by simp
        _ ≤ ∏ i, ‖w - ρ i‖ :=
          Finset.prod_le_prod₀ (fun i _ => by norm_num) (fun i _ => hfac i)
    have hfw := hM w hw.le
    rw [hfg w, norm_mul] at hfw
    have h1 : (1 / 8 : ℝ) ^ n * ‖g w‖ ≤ M * ‖f c‖ :=
      (mul_le_mul_of_nonneg_right w728137 (norm_nonneg _)).trans hfw
    have w376869 : (8 : ℝ) ^ n * (1 / 8) ^ n = 1 := by rw [← mul_pow]; norm_num
    calc ‖g w‖ = (8 : ℝ) ^ n * ((1 / 8) ^ n * ‖g w‖) := by rw [← mul_assoc, w376869, one_mul]
      _ ≤ 8 ^ n * (M * ‖f c‖) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = M * ‖f c‖ * 8 ^ n := by ring
  have hball : ‖g z‖ ≤ M * ‖f c‖ * 8 ^ n := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball c (15 / 8))
      Metric.isBounded_ball hg.diffContOnCl
    · rwa [frontier_ball c (by norm_num)]
    · rw [closure_ball c (by norm_num), Metric.mem_closedBall, dist_eq_norm]
      linarith
  have w171610 : ‖f c‖ ≤ (7 / 4 : ℝ) ^ n * ‖g c‖ := by
    rw [hfg c, norm_mul, norm_prod]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc ∏ i, ‖c - ρ i‖ ≤ ∏ _i : Fin n, (7 / 4 : ℝ) :=
          Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
            (fun i _ => by rw [norm_sub_rev]; exact hρ i)
      _ = (7 / 4) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have w428469 : (14 : ℝ) ^ n = (7 / 4) ^ n * 8 ^ n := by rw [← mul_pow]; norm_num
  calc ‖g z‖ ≤ M * ‖f c‖ * 8 ^ n := hball
    _ ≤ M * ((7 / 4) ^ n * ‖g c‖) * 8 ^ n := by gcongr
    _ = M * 14 ^ n * ‖g c‖ := by rw [w428469]; ring

end w920300.w166495
