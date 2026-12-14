module

public import P.M29208
public import P.M76774
public import P.M83020

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology

theorem w250881 (a : ℕ → ℝ) {u : ℝ} {N : ℕ} (hN : exp u < N + 1) :
    w006301 a (exp u) = ∑ p ∈ w943650 N, a p * log p * max (u - log p) 0 := by
  rw [w006301, w400733 hN]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp0 : (0 : ℝ) < p := by
    simp only [w943650, Finset.mem_filter, Finset.mem_Ioc] at hp
    exact_mod_cast hp.1.1
  split_ifs with h
  · rw [log_div (exp_pos u).ne' hp0.ne', log_exp, max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith [not_le.mp h]), mul_zero]

theorem w366915 (a : ℕ → ℝ) :
    Continuous fun u : ℝ => w006301 a (exp u) := by
  rw [continuous_iff_continuousAt]
  intro u
  obtain ⟨N, hN⟩ := exists_nat_gt (exp u)
  have w000881 : (fun v => ∑ p ∈ w943650 N, a p * log p * max (v - log p) 0) =ᶠ[𝓝 u]
      fun v => w006301 a (exp v) := by
    filter_upwards [continuous_exp.continuousAt.eventually_lt continuousAt_const hN] with v w573381
    exact (w250881 a (by linarith)).symm
  refine ContinuousAt.congr ?_ w000881
  exact (continuous_finsetSum _ fun p _ =>
    continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)).continuousAt

theorem w262990 {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (u : ℝ) :
    0 ≤ w006301 a (exp u) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (exp u)
  rw [w250881 a (by linarith)]
  exact Finset.sum_nonneg fun p _ =>
    mul_nonneg (mul_nonneg (ha p) (log_natCast_nonneg p)) (le_max_right _ _)

theorem w998381 {a : ℕ → ℝ} (ha' : ∀ p, a p ≤ 1) (u : ℝ) :
    w006301 a (exp u) ≤ w943886 (exp u) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (exp u)
  rw [w250881 a (by linarith), w185713 (by linarith)]
  refine Finset.sum_le_sum fun p _ => ?_
  have h0 : 0 ≤ log (p : ℝ) * max (u - log p) 0 :=
    mul_nonneg (log_natCast_nonneg p) (le_max_right _ _)
  rw [mul_assoc]
  exact mul_le_of_le_one_left h0 (ha' p)

theorem w695337 {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) (u : ℝ) :
    |w006301 a (exp u) * exp (-u) - α| ≤ 2 := by
  have h1 := w262990 ha u
  have h2 := (w998381 ha' u).trans (w114907 u)
  have he : exp u * exp (-u) = 1 := by rw [← exp_add]; simp
  have hpos : 0 < exp (-u) := exp_pos _
  have h4 : log (4 : ℝ) < 2 := by
    have : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
      norm_num
    linarith [log_two_lt_d9]
  have hA : 0 ≤ w006301 a (exp u) * exp (-u) := mul_nonneg h1 hpos.le
  have hB : w006301 a (exp u) * exp (-u) ≤ log 4 := by
    calc w006301 a (exp u) * exp (-u) ≤ log 4 * exp u * exp (-u) :=
          mul_le_mul_of_nonneg_right h2 hpos.le
      _ = log 4 := by rw [mul_assoc, he, mul_one]
  rw [abs_le]
  constructor <;> linarith

theorem w711355 {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ 1) (α u : ℝ) :
    |w006301 a (exp u) * exp (-u) - α| ≤ 2 + |α| := by
  have h := w695337 ha ha' le_rfl zero_le_one u
  rw [sub_zero] at h
  calc |w006301 a (exp u) * exp (-u) - α|
      ≤ |w006301 a (exp u) * exp (-u)| + |α| := abs_sub _ _
    _ ≤ 2 + |α| := by linarith

theorem w687988 (a : ℕ → ℝ) (α : ℝ) :
    Continuous fun u : ℝ => w006301 a (exp u) * exp (-u) - α :=
  ((w366915 a).mul (continuous_exp.comp continuous_neg)).sub
    continuous_const

theorem w652635 (a : ℕ → ℝ) (α t : ℝ) :
    HasDerivAt (w788793 a α)
      (w006301 a (exp t) * exp (-t) - α) t :=
  ((w687988 a α).integral_hasStrictDerivAt 0 t).hasDerivAt

theorem w510801 (a : ℕ → ℝ) (α : ℝ) :
    Continuous (w788793 a α) :=
  continuous_iff_continuousAt.2 fun t => (w652635 a α t).continuousAt

theorem w152370 {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ 1)
    (α t : ℝ) : |w788793 a α t| ≤ (2 + |α|) * |t| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := 2 + |α|)
    (f := fun u : ℝ => w006301 a (exp u) * exp (-u) - α)
    fun u _ => by rw [Real.norm_eq_abs]; exact w711355 ha ha' α u
  simpa [w788793, Real.norm_eq_abs] using h

theorem w435656 {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    LipschitzWith 2 (w788793 a α) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hc := w687988 a α
  rw [Real.dist_eq, Real.dist_eq, w788793, w788793,
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (C := 2)
    (f := fun u : ℝ => w006301 a (exp u) * exp (-u) - α)
    fun u _ => by rw [Real.norm_eq_abs]; exact w695337 ha ha' hα hα' u
  rw [Real.norm_eq_abs] at hb
  simpa using hb

end w883580
