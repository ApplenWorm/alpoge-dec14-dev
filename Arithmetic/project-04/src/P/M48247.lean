import Mathlib

namespace w439130.w705092.v262492.w806877

theorem w732059 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {v : E → ℝ} {x : E} (hd : DifferentiableAt ℝ v x)
    (hom : ∀ s > (0 : ℝ), ∀ z, v (s • z) = s ^ (n + 1) * v z) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > (0 : ℝ), ∀ l > (0 : ℝ), ∀ z : E, ‖z‖ ≤ r * l →
      |v (l • x + z) - l ^ (n + 1) * v x - l ^ n * fderiv ℝ v x z| ≤ δ * l ^ n * ‖z‖ := by
  have hlo := hd.hasFDerivAt.isLittleO
  rw [Asymptotics.isLittleO_iff] at hlo
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp (hlo hδ)
  refine ⟨ρ / 2, by positivity, fun l hl z hz => ?_⟩
  have w752278 : dist (x + l⁻¹ • z) x < ρ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hl]
    calc l⁻¹ * ‖z‖ ≤ l⁻¹ * (ρ / 2 * l) := by gcongr
      _ = ρ / 2 := by field_simp
      _ < ρ := by linarith
  have key := hball w752278
  simp only [add_sub_cancel_left, Real.norm_eq_abs, norm_smul, map_smul, smul_eq_mul, abs_inv,
    abs_of_pos hl] at key
  have w290885 : l • x + z = l • (x + l⁻¹ • z) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
  rw [w290885, hom l hl]
  have hsplit : l ^ (n + 1) * v (x + l⁻¹ • z) - l ^ (n + 1) * v x - l ^ n * fderiv ℝ v x z =
      l ^ (n + 1) * (v (x + l⁻¹ • z) - v x - l⁻¹ * fderiv ℝ v x z) := by
    field_simp
    ring
  rw [hsplit, abs_mul, abs_of_pos (by positivity)]
  calc l ^ (n + 1) * |v (x + l⁻¹ • z) - v x - l⁻¹ * fderiv ℝ v x z|
      ≤ l ^ (n + 1) * (δ * (l⁻¹ * ‖z‖)) := by gcongr
    _ = δ * l ^ n * ‖z‖ := by field_simp; ring

end w439130.w705092.v262492.w806877
