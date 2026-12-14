import Mathlib

noncomputable section

open MeasureTheory Metric Filter Topology

namespace w675311.w383840

theorem w375114 (n : ℕ) {s : ℝ} (s0 : 0 < s) (B : NNReal) : ∃ b : ℝ, ∀ (z : Fin n → ℂ) (a : ℂ), ENNReal.ofReal (‖a‖ ^ 2) * volume (ball z s) ≤ B → ‖a‖ ≤ b := by
  obtain ⟨v, v0, w573381⟩ : ∃ v : ℝ, 0 < v ∧ volume (ball (0 : Fin n → ℂ) s) = ENNReal.ofReal v :=
    ⟨_, ENNReal.toReal_pos (measure_ball_pos _ _ s0).ne' measure_ball_lt_top.ne, (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm⟩
  refine ⟨1 + B / v, fun z a h => ?_⟩
  rw [Measure.addHaar_ball_center, w573381, ← ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_le_coe, ← le_div_iff₀ v0] at h
  nlinarith [sq_nonneg (‖a‖ - 1), norm_nonneg a]

theorem w024052 (n : ℕ) : Differentiable ℂ fun q : Fin (n + 1) → ℂ => (Fin.tail q : Fin n → ℂ) := differentiable_pi.2 fun i => differentiable_apply i.succ

theorem w953791 {n : ℕ} {U : Set (Fin n → ℂ)} {t : (Fin n → ℂ) → ℂ} (h : DifferentiableOn ℂ t U) : DifferentiableOn ℂ (fun ξ => (Fin.cons (t ξ) ξ : Fin (n + 1) → ℂ)) U :=
  differentiableOn_pi.2 fun i => Fin.cases h (fun i => (differentiable_apply i).differentiableOn) i

theorem v807956 {n : ℕ} {P : Set ((Fin n → ℂ) × ℂ)} {Ω : Set (Fin (n + 1) → ℂ)} {root : (Fin (n + 1) → ℂ) → ℂ} {q : Fin (n + 1) → ℂ} (o : Ω ∈ 𝓝 q)
    (c : ContinuousOn root Ω) (m : ∀ q ∈ Ω, (Fin.tail q, root q) ∈ P) {t : (Fin n → ℂ) → ℂ} (e : ∀ᶠ p in 𝓝[P] (Fin.tail q, root q), t p.1 = p.2)
    {h : ℕ → (Fin n → ℂ) × ℂ → ℂ} {ρ r : ℝ} (w873201 : 0 < ρ) (w575353 : 0 < r) (d : ∀ i, DifferentiableOn ℂ (fun ξ => h i (ξ, t ξ)) (ball (Fin.tail q) ρ))
    (mv : ∀ i y s, 0 < s → ball y s ⊆ ball (Fin.tail q) ρ →
      ENNReal.ofReal (‖h i (y, t y)‖ ^ 2) * volume (ball y s) ≤ ∫⁻ z in ball y s, ENNReal.ofReal (‖h i (z, t z)‖ ^ 2))
    {B : NNReal} (hB : ∀ i, ∫⁻ z in ball (Fin.tail q) r, ENNReal.ofReal (‖h i (z, t z)‖ ^ 2 * Real.exp (-0)) ≤ B) :
    ∃ s > 0, ∃ b, ∀ᶠ k in atTop, DifferentiableOn ℂ (fun z => h k (Fin.tail z, root z)) (ball q s) ∧ ∀ z ∈ ball q s, ‖h k (Fin.tail z, root z)‖ ≤ b := by
  have s0 : 0 < min ρ r / 2 := by positivity
  have s1 := min_le_left ρ r
  have s2 := min_le_right ρ r
  obtain ⟨b, hb⟩ := w375114 n s0 B
  have T : Tendsto (fun z => (Fin.tail z, root z)) (𝓝 q) (𝓝[P] (Fin.tail q, root q)) :=
    tendsto_nhdsWithin_iff.2 ⟨(w024052 n).continuous.continuousAt.prodMk (c.continuousAt o), eventually_of_mem o m⟩
  obtain ⟨s, p, hs⟩ := Metric.eventually_nhds_iff_ball.1 ((T.eventually e).and ((w024052 n).continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ s0)))
  refine ⟨s, p, b, .of_forall fun k => ⟨(((d k).comp (w024052 n).differentiableOn fun z hz => ball_subset_ball (by linarith) (hs z hz).2)).congr fun z hz => ?_, fun z hz => ?_⟩⟩
  · exact congrArg (fun x => h k (Fin.tail z, x)) (hs z hz).1.symm
  · have a : dist (Fin.tail z) (Fin.tail q) < min ρ r / 2 := (hs z hz).2
    have := hB k
    simp only [neg_zero, Real.exp_zero, mul_one] at this
    rw [← show t (Fin.tail z) = root z from (hs z hz).1]
    exact hb _ _ ((mv k _ _ s0 (ball_subset_ball' (by linarith))).trans ((lintegral_mono_set (ball_subset_ball' (by linarith))).trans this))

end w675311.w383840
