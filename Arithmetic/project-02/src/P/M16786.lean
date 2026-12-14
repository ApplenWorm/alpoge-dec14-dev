import P.M43332

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

namespace w249759

private theorem w617729 {n : ℕ} {ξ w : v506607 n} (hw : w ∈ ball ξ 2) :
    1 + w142498 w ≤ (8 * n + 2) * (1 + w142498 ξ) := by
  have h1 := w785054 ξ (w - ξ)
  have h2 := w975710 (w - ξ)
  have h3 : ‖w - ξ‖ ^ 2 ≤ 2 ^ 2 := by
    gcongr
    exact (mem_ball_iff_norm.1 hw).le
  rw [add_sub_cancel] at h1
  rw [Fintype.card_fin] at h2
  have h4 : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith [w584610 ξ, mul_nonneg h4 (w584610 ξ), mul_le_mul_of_nonneg_left h3 h4]

theorem w640240 {n : ℕ} (Δ : MvPolynomial (Fin n) ℂ) : ∃ K > (0 : ℝ), ∀ ξ ζ : v506607 n, ‖ζ - ξ‖ ≤ 1 →
    ‖MvPolynomial.eval ζ Δ - MvPolynomial.eval ξ Δ‖ ≤ K * (1 + w142498 ξ) ^ Δ.totalDegree * ‖ζ - ξ‖ := by
  obtain ⟨C, hC, hb⟩ := w111741 Δ
  refine ⟨C * (8 * n + 2) ^ Δ.totalDegree, by positivity, fun ξ ζ hζ => ?_⟩
  have key : ∀ w ∈ ball ξ 2,
      ‖MvPolynomial.eval w Δ‖ ≤ C * (8 * n + 2) ^ Δ.totalDegree * (1 + w142498 ξ) ^ Δ.totalDegree := by
    intro w hw
    rw [mul_assoc, ← mul_pow]
    refine (hb w).trans ?_
    have h0 := w754003 w
    gcongr
    exact w617729 hw
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball (c := ξ) (z := ζ) (R₁ := 2)
    (R₂ := 2 * (C * (8 * n + 2) ^ Δ.totalDegree * (1 + w142498 ξ) ^ Δ.totalDegree))
    (w247572 Δ).differentiableOn (fun w hw => by
      rw [mem_closedBall_iff_norm]
      linarith [norm_sub_le (MvPolynomial.eval w Δ) (MvPolynomial.eval ξ Δ), key w hw,
        key ξ (mem_ball_self two_pos)]) (mem_ball_iff_norm.2 (by linarith))
  simpa [dist_eq_norm] using h

end w249759

theorem w435138 : w551207 := by
  intro n Δ
  obtain ⟨C, hC, hb⟩ := w111741 Δ
  obtain ⟨K, hK, hL⟩ := w249759.w640240 Δ
  refine ⟨min C⁻¹ (2 * K)⁻¹, by positivity, fun ξ => ?_⟩
  have hN : 0 < (1 + w142498 ξ) ^ Δ.totalDegree := pow_pos (w754003 ξ) _
  have h1 : min C⁻¹ (2 * K)⁻¹ * ‖MvPolynomial.eval ξ Δ‖ ≤ (1 + w142498 ξ) ^ Δ.totalDegree :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans ((inv_mul_le_iff₀ hC).2 (hb ξ))
  refine ⟨h1, fun ζ hζ => ?_⟩
  rw [mem_closedBall_iff_norm] at hζ
  have h2 := hL ξ ζ (hζ.trans ((div_le_one hN).2 h1))
  have h3 := ((le_div_iff₀ hN).1 hζ).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
  rw [le_inv_mul_iff₀ (by positivity)] at h3
  linarith

end w439130.w705092.v776857
