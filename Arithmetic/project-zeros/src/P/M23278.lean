module

public import P.M04716
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

namespace w920300.w983485

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem w144968 (D : v478720 sh) (k : D.idx) (t0 : ℝ) : ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ,
    ∀ δ s : ℝ, 0 < δ → δ ≤ r → |s| ≤ r →
      |D.v668546 k δ (t0 + s) -
          (analyticOrderNatAt (D.fn k) (1 / 2 + t0 * I) : ℝ) * (δ / (δ ^ 2 + s ^ 2))| ≤ M := by
  set ρ : ℂ := 1 / 2 + t0 * I with hρ
  have w741467 : AnalyticOnNhd ℂ (D.fn k) Set.univ := fun z _ => (D.w112260 k).analyticAt z
  have h2 : analyticOrderAt (D.fn k) 2 ≠ ⊤ := by
    have w376289 : D.fn k 2 ≠ 0 := D.w566979 k 2 (by norm_num)
    rw [((D.w112260 k).analyticAt 2).analyticOrderAt_eq_zero.mpr w376289]
    exact ENat.zero_ne_top
  have w610867 : analyticOrderAt (D.fn k) ρ ≠ ⊤ :=
    w741467.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ _)
      (Set.mem_univ _) h2
  set m := analyticOrderNatAt (D.fn k) ρ with hm
  have w835561 : analyticOrderAt (D.fn k) ρ = m := (Nat.cast_analyticOrderNatAt w610867).symm
  obtain ⟨g, hga, hgne, hfg⟩ := ((D.w112260 k).analyticAt ρ).analyticOrderAt_eq_natCast.mp w835561
  have w000881 : ∀ᶠ z in nhds ρ, D.fn k z = (z - ρ) ^ m • g z ∧ AnalyticAt ℂ g z ∧ g z ≠ 0 :=
    hfg.and (hga.eventually_analyticAt.and (hga.continuousAt.eventually_ne hgne))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp w000881
  have hKsub : Metric.closedBall ρ (ε / 2) ⊆ Metric.ball ρ ε :=
    Metric.closedBall_subset_ball (by linarith)
  have hcont : ContinuousOn (logDeriv g) (Metric.closedBall ρ (ε / 2)) := by
    intro z hz
    have hz' := hball z (hKsub hz)
    exact ((hz'.2.1.deriv.continuousAt).div hz'.2.1.continuousAt hz'.2.2).continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_closedBall ρ (ε / 2)).exists_bound_of_continuousOn hcont
  refine ⟨ε / 4, by positivity, M, fun δ s hδ hδr hs => ?_⟩
  set z : ℂ := 1 / 2 + δ + ((t0 + s : ℝ) : ℂ) * I with hz
  have hzρ : z - ρ = δ + s * I := by
    rw [hz, hρ]; push_cast; ring
  have hdist : dist z ρ ≤ ε / 2 := by
    rw [dist_eq_norm, hzρ]
    calc ‖(δ : ℂ) + s * I‖ ≤ ‖(δ : ℂ)‖ + ‖(s : ℂ) * I‖ := norm_add_le _ _
      _ = |δ| + |s| := by simp
      _ ≤ ε / 2 := by rw [abs_of_pos hδ]; linarith
  have w769612 : z ∈ Metric.closedBall ρ (ε / 2) := Metric.mem_closedBall.mpr hdist
  have w552476 := hKsub w769612
  have w713276 : z - ρ ≠ 0 := by
    rw [hzρ]; intro h
    have h' := congrArg Complex.re h
    simp at h'
    linarith
  have hloc : D.fn k =ᶠ[nhds z] fun w => (w - ρ) ^ m * g w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds w552476] with w hw
    simpa [smul_eq_mul] using (hball w hw).1
  have w101753 := hball z w552476
  have w463900 : logDeriv (D.fn k) z = (m : ℂ) / (z - ρ) + logDeriv g z := by
    rw [logDeriv_apply, hloc.deriv_eq, hloc.self_of_nhds, ← logDeriv_apply]
    rw [show (fun w => (w - ρ) ^ m * g w) = (fun w => (w - ρ) ^ m) * g from rfl,
      logDeriv_mul (f := fun w => (w - ρ) ^ m) z (pow_ne_zero _ w713276) w101753.2.2
      (by fun_prop) w101753.2.1.differentiableAt]
    rw [logDeriv_fun_pow (f := fun w => w - ρ) (by fun_prop)]
    congr 1
    rw [logDeriv_apply]
    simp [deriv_sub_const]
    field_simp
  have w795422 : ((m : ℂ) / (z - ρ)).re = (m : ℝ) * (δ / (δ ^ 2 + s ^ 2)) := by
    rw [hzρ, Complex.div_re]
    simp [Complex.normSq_apply]
    ring
  have hw : D.v668546 k δ (t0 + s) = (logDeriv (D.fn k) z).re := rfl
  rw [hw, w463900, Complex.add_re, w795422, add_sub_cancel_left]
  exact (Complex.abs_re_le_norm _).trans (hM z w769612)

end w920300.w983485
