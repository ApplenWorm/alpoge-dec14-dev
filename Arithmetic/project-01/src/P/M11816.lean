import Mathlib

open Matrix Filter Topology
open scoped InnerProductSpace

namespace w341306.w556393
variable {V T : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {p : ℕ} {l : Filter T} {x : Fin p → V} {y : T → Fin p → V}
  (h : ∀ a b, Tendsto (fun t => ⟪y t a, y t b⟫_ℂ) l (𝓝 ⟪x a, x b⟫_ℂ))
include h

theorem w349824 : Tendsto (fun t => (gram ℂ (y t)).det.re) l (𝓝 (gram ℂ x).det.re) :=
  ((Complex.continuous_re.comp continuous_id.matrix_det).tendsto (gram ℂ x)).comp (tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 (h a))

theorem low (li : LinearIndependent ℂ x) : ∃ c > (0 : ℝ), ∀ᶠ t in l, ∀ v : Fin p → ℂ, c * ‖v‖ ^ 2 ≤ ‖∑ a, v a • y t a‖ ^ 2 := by
  obtain ⟨K, K0, hK⟩ := (Fintype.linearCombination ℂ x).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 (linearIndependent_iff_injective_fintypeLinearCombination.1 li))
  have w450000 : (0 : ℝ) < K := K0
  have e : Tendsto (fun t => ∑ a, ∑ b, ‖⟪y t a, y t b⟫_ℂ - ⟪x a, x b⟫_ℂ‖) l (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun a _ => tendsto_finsetSum Finset.univ fun b _ => tendsto_iff_norm_sub_tendsto_zero.1 (h a b)
  refine ⟨(K ^ 2 : ℝ)⁻¹ / 2, by positivity, (e.eventually_le_const (by positivity : (0 : ℝ) < (K ^ 2 : ℝ)⁻¹ / 2)).mono fun t q v => ?_⟩
  have a : (K ^ 2 : ℝ)⁻¹ * ‖v‖ ^ 2 ≤ ‖∑ a, v a • x a‖ ^ 2 := by
    rw [inv_mul_le_iff₀ (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hK.le_mul_norm (map_zero _) v) 2
  have b : ‖⟪∑ a, v a • y t a, ∑ a, v a • y t a⟫_ℂ - ⟪∑ a, v a • x a, ∑ a, v a • x a⟫_ℂ‖ ≤ (∑ a, ∑ b, ‖⟪y t a, y t b⟫_ℂ - ⟪x a, x b⟫_ℂ‖) * ‖v‖ ^ 2 := by
    rw [sum_inner, sum_inner, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun a _ => ?_
    rw [inner_sum, inner_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun b _ => ?_
    rw [inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, ← mul_sub, ← mul_sub, ← mul_assoc, norm_mul, norm_mul, RCLike.norm_conj, mul_comm, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_le_pi_norm v a) (norm_le_pi_norm v b) (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofReal_pow, ← RCLike.ofReal_sub, RCLike.norm_ofReal] at b
  linarith [(abs_le.1 b).1, mul_le_mul_of_nonneg_right q (sq_nonneg ‖v‖)]

end w341306.w556393
