module

public import P.M39422

@[expose] public section

namespace w920300.w124839

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem w611427 {a b : ℝ} (hab : a ≤ b) {g g' : ℝ → ℝ} (hg : Set.EqOn g g' (Set.Ioo a b)) :
    ∫ u in a..b, g u = ∫ u in a..b, g' u := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo hg

theorem w914678 {g : ℝ → ℝ} (hg : Measurable g) {K : ℝ} (hK : ∀ u, |g u| ≤ K)
    (a b : ℝ) : IntervalIntegrable g volume a b := by
  refine (intervalIntegrable_const (c := K)).mono_fun hg.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun u => ?_
  show ‖g u‖ ≤ |K|
  rw [Real.norm_eq_abs]
  exact (hK u).trans (le_abs_self K)

theorem w181754 {g : ℝ → ℝ} {T Δ : ℝ} {R : ℕ} (hΔ : 0 < Δ) (hRT : (R : ℝ) * Δ ≤ T)
    (hg : ∀ a b, IntervalIntegrable g volume a b) (h0 : ∀ u, (R : ℝ) * Δ ≤ u → u ≤ T → g u = 0) :
    ∫ u in (0 : ℝ)..T, g u = ∑ r ∈ Finset.range R, ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, g u := by
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := g) (μ := volume)
    (a := fun k : ℕ => (k : ℝ) * Δ) (n := R) (fun k _ => hg _ _)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul] at hsum
  rw [hsum, ← intervalIntegral.integral_add_adjacent_intervals (hg 0 ((R : ℝ) * Δ)) (hg _ T)]
  have hz : ∫ u in (R : ℝ) * Δ..T, g u = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
    · simp
    intro u hu
    rw [Set.uIcc_of_le hRT] at hu
    exact h0 u hu.1 hu.2
  rw [hz, add_zero]

theorem w262723 {Δ : ℝ} (hΔ : 0 < Δ) {R r : ℕ} (hr : r < R) (h : ℕ → ℝ → ℝ) (c : ℕ → ℝ)
    (w136683 : ∀ (r : ℕ) (u : ℝ), u ∉ Set.Ico ((r : ℝ) * Δ) ((r : ℝ) * Δ + Δ) → h r u = 0) {u : ℝ}
    (hu1 : (r : ℝ) * Δ ≤ u) (hu2 : u < (r : ℝ) * Δ + Δ) :
    ∑ r' ∈ Finset.range R, c r' * h r' u = c r * h r u := by
  rw [Finset.sum_eq_single r]
  · intro r' _ hr'
    rw [w136683 r' u, mul_zero]
    intro hu'
    rcases Nat.lt_or_gt_of_ne hr' with h1 | h1
    · have h2 : (r' : ℝ) + 1 ≤ r := by exact_mod_cast h1
      have := mul_le_mul_of_nonneg_right h2 hΔ.le
      linarith [hu'.2]
    · have h2 : (r : ℝ) + 1 ≤ r' := by exact_mod_cast h1
      have := mul_le_mul_of_nonneg_right h2 hΔ.le
      linarith [hu'.1]
  · intro hr'
    exact absurd (Finset.mem_range.2 hr) hr'

theorem w063249 {Δ : ℝ} (hΔ : 0 < Δ) {R : ℕ} (h : ℕ → ℝ → ℝ) (c : ℕ → ℝ)
    (w136683 : ∀ (r : ℕ) (u : ℝ), u ∉ Set.Ico ((r : ℝ) * Δ) ((r : ℝ) * Δ + Δ) → h r u = 0) {u : ℝ}
    (hu : u < 0 ∨ (R : ℝ) * Δ ≤ u) : ∑ r ∈ Finset.range R, c r * h r u = 0 := by
  refine Finset.sum_eq_zero fun r hr => ?_
  rw [w136683 r u, mul_zero]
  intro hu'
  rcases hu with hu | hu
  · have : (0 : ℝ) ≤ r * Δ := by positivity
    linarith [hu'.1]
  · have h2 : (r : ℝ) + 1 ≤ R := by exact_mod_cast Finset.mem_range.1 hr
    have := mul_le_mul_of_nonneg_right h2 hΔ.le
    linarith [hu'.2]

theorem w197536 {γ : ℝ} {ψ : G → ℂ} {u0 T Δ : ℝ} (hΔ : 0 < Δ) {R r : ℕ} (hr : r < R) (τ : G)
    {u : ℝ} (hu1 : (r : ℝ) * Δ ≤ u) (hu2 : u < ((r : ℝ) + 1) * Δ) :
    w211789 γ ψ u0 T Δ R τ u = (∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ := by
  unfold w211789
  rw [Finset.sum_eq_single r]
  · rw [if_pos ⟨hu1, hu2⟩]
  · intro r' _ hr'
    rw [if_neg]
    rintro ⟨w860464, h2'⟩
    rcases Nat.lt_or_gt_of_ne hr' with h1 | h1
    · have h2 : (r' : ℝ) + 1 ≤ r := by exact_mod_cast h1
      have := mul_le_mul_of_nonneg_right h2 hΔ.le
      linarith
    · have h2 : (r : ℝ) + 1 ≤ r' := by exact_mod_cast h1
      have := mul_le_mul_of_nonneg_right h2 hΔ.le
      linarith
  · intro hr'
    exact absurd (Finset.mem_range.2 hr) hr'

theorem w381067 {γ : ℝ} {ψ : G → ℂ} {u0 T Δ : ℝ} (hΔ : 0 < Δ) {R : ℕ} (τ : G) {u : ℝ}
    (hu : u < 0 ∨ (R : ℝ) * Δ ≤ u) : w211789 γ ψ u0 T Δ R τ u = 0 := by
  unfold w211789
  refine Finset.sum_eq_zero fun r hr => ?_
  rw [if_neg]
  rintro ⟨w860464, h2'⟩
  rcases hu with hu | hu
  · have : (0 : ℝ) ≤ r * Δ := by positivity
    linarith
  · have h2 : (r : ℝ) + 1 ≤ R := by exact_mod_cast Finset.mem_range.1 hr
    have := mul_le_mul_of_nonneg_right h2 hΔ.le
    linarith

end w920300.w124839
