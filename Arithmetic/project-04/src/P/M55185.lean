import P.M61363
import P.M39109

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w439130.w772194.w254185

theorem w846535 (hL : w566298) (hG : w010338) (w501723 : w915377) {N : ℕ} {X : ℂ → v506607 N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (h0 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0)
    (h1 : ∀ z ∈ sphere (0 : ℂ) 1, w142498 (X z) = 1) : ∀ z ∈ closedBall (0 : ℂ) 1, w142498 (X z) ≤ 1 := by
  have hpos : ∀ y : v506607 N, y ≠ 0 → 0 < w142498 y := by
    intro y hy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
      (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have w463900 : ∀ y : v506607 N, y ≠ 0 → ContDiffAt ℝ 2 (fun w : v506607 N => Real.log (w142498 w)) y := by
    intro y hy
    have hn : ContDiff ℝ 2 (w142498 : v506607 N → ℝ) := by
      unfold w142498
      exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
    exact (Real.contDiffAt_log.mpr (hpos y hy).ne').comp y hn.contDiffAt
  have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => Real.log (w142498 (X t))) z := by
    intro z hz
    exact (w463900 (X z) (h0 z hz)).comp z ((hX z hz).restrictScalars.contDiffAt)
  have w052155 : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ w292380 (fun t => Real.log (w142498 (X t))) z 1 := by
    intro z hz
    have hz' := ball_subset_closedBall hz
    have h := hL.2.1 ℂ (v506607 N) (fun w => Real.log (w142498 w)) X z 1 (w463900 (X z) (h0 z hz')) (hX z hz')
    rw [show (fun t => Real.log (w142498 (X t))) = (fun w => Real.log (w142498 w)) ∘ X from rfl, h]
    have hg := ((w501723 N 0).2 (X z) (h0 z hz')).2 (fderiv ℂ X z 1)
    rw [hg.1]
    exact hg.2.1
  have hM : ∀ z ∈ sphere (0 : ℂ) 1, Real.log (w142498 (X z)) ≤ 0 := by
    intro z hz
    rw [h1 z hz, Real.log_one]
  intro z hz
  have h := w762680.w540819 hL hG hu w052155 hM z hz
  by_contra hc
  exact absurd h (not_le.mpr (Real.log_pos (not_le.mp hc)))

end w439130.w772194.w254185
