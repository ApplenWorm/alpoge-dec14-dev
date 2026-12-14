import P.M42699
set_option autoImplicit false

open Matrix
open scoped InnerProductSpace

namespace w341306.w776185.w654583
theorem w857491 {r : ℕ} {T : Matrix (Fin r) (Fin r) ℂ} (h : IsNilpotent T) : T ^ r = 0 := by
  have e := sub_eq_zero.1 (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero
  have q := Matrix.aeval_self_charpoly T
  rwa [e, map_pow, Polynomial.aeval_X, Fintype.card_fin] at q
theorem v122109 {r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (v : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] E)
    (hb : Function.Bijective v) (hi : ∀ Y Z, ⟪v Y, v Z⟫_ℂ = trace (Yᴴ * Z)) :
    ∃ c > (0 : ℝ), ∀ T, IsNilpotent T → c * ‖v T‖ ^ 2 ≤ ‖v (Tᴴ * T - T * Tᴴ)‖ := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  let w := LinearEquiv.ofBijective v hb
  have w364621 : Continuous w.symm := w.symm.toLinearMap.continuous_of_finiteDimensional
  have w321856 : Continuous v := v.continuous_of_finiteDimensional
  obtain ⟨c, c0, hc⟩ := ((isCompact_sphere (0 : E) 1).inter_right (isClosed_eq (w364621.pow r) (continuous_const (y := 0)))).exists_forall_le'
    (f := fun x => ‖v ((w.symm x)ᴴ * w.symm x - w.symm x * (w.symm x)ᴴ)‖) (a := 0)
    (w321856.comp ((w364621.matrix_conjTranspose.mul w364621).sub (w364621.mul w364621.matrix_conjTranspose))).norm.continuousOn fun x hx => by
      obtain ⟨T, rfl⟩ := w.surjective x
      have n1 : ‖v T‖ = 1 := mem_sphere_zero_iff_norm.1 hx.1
      have w570428 : w.symm (w T) ^ r = 0 := hx.2
      rw [w.symm_apply_apply] at w570428 ⊢
      refine norm_pos_iff.2 fun z => ?_
      have cm : Commute Tᴴ T := sub_eq_zero.1 (hb.1 (z.trans (map_zero v).symm))
      have tr := (Matrix.isNilpotent_trace_of_isNilpotent (M := Tᴴ * T) ⟨r, by rw [cm.mul_pow, w570428, mul_zero]⟩).eq_zero
      rw [← hi, inner_self_eq_zero] at tr
      rw [tr, norm_zero] at n1
      exact zero_ne_one n1
  refine ⟨c, c0, fun T hT => ?_⟩
  rcases (norm_nonneg (v T)).eq_or_lt with z | z
  · rw [← z, zero_pow two_ne_zero, mul_zero]
    exact norm_nonneg _
  obtain ⟨s, hs⟩ : ∃ s : ℂ, ‖s‖ = ‖v T‖⁻¹ := ⟨(‖v T‖⁻¹ : ℝ), Complex.norm_of_nonneg (inv_pos.2 z).le⟩
  have q := hc (w (s • T)) ⟨mem_sphere_zero_iff_norm.2 (by
    show ‖v (s • T)‖ = 1
    rw [map_smul, norm_smul, hs, inv_mul_cancel₀ z.ne']), by
      show w.symm (w (s • T)) ^ r = 0
      rw [w.symm_apply_apply, smul_pow, w857491 hT, smul_zero]⟩
  have e : (s • T)ᴴ * (s • T) - (s • T) * (s • T)ᴴ = (star s * s) • (Tᴴ * T - T * Tᴴ) := by
    rw [conjTranspose_smul, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm s, smul_sub]
  beta_reduce at q
  rw [w.symm_apply_apply, e, map_smul, norm_smul, norm_mul, norm_star, hs, ← mul_inv, ← sq, le_inv_mul_iff₀ (pow_pos z 2), mul_comm] at q
  exact q
theorem v537254 {r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (v : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] E)
    (hb : Function.Bijective v) (hi : ∀ Y Z, ⟪v Y, v Z⟫_ℂ = trace (Yᴴ * Z)) :
    ∃ c > (0 : ℝ), ∀ (T : Matrix (Fin r) (Fin r) ℂ) (p : ℕ) (N : Fin p → Matrix (Fin r) (Fin r) ℂ), IsNilpotent T → Orthonormal ℂ (fun a => v (N a)) →
      v T ∈ Submodule.span ℂ (Set.range fun a => v (N a)) → c * ‖v T‖ ^ 2 ≤ ∑ a, ‖v (Tᴴ * N a - N a * Tᴴ)‖ ^ 2 := by
  obtain ⟨c, c0, hc⟩ := v122109 v hb hi
  refine ⟨c ^ 2, pow_pos c0 2, fun T p N hT on mem => ?_⟩
  rcases (norm_nonneg (v T)).eq_or_lt with z | z
  · rw [← z, zero_pow two_ne_zero, mul_zero]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 mem
  have e : ∑ a, l a • N a = T := hb.1 (by rw [map_sum, ← hl]; simp only [map_smul])
  have b : ∑ a, ‖l a‖ ^ 2 ≤ ‖v T‖ ^ 2 := by
    refine le_trans (Finset.sum_congr rfl fun a _ => ?_).le (on.sum_inner_products_le (s := Finset.univ) (v T))
    rw [← hl, on.inner_right_fintype l a]
  have q := hc T hT
  generalize Tᴴ = S at q ⊢
  have u : ‖v (S * T - T * S)‖ ≤ ∑ a, ‖l a‖ * ‖v (S * N a - N a * S)‖ := by
    have e' : S * T - T * S = ∑ a, l a • (S * N a - N a * S) := by
      simp only [← e, Finset.mul_sum, Finset.sum_mul, smul_sub, Finset.sum_sub_distrib, mul_smul_comm, smul_mul_assoc]
    rw [e', map_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_congr rfl fun a _ => by rw [map_smul, norm_smul]).le
  have k := ((pow_le_pow_left₀ (by positivity) (q.trans u) 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)).trans
    (mul_le_mul_of_nonneg_right b (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) k) (pow_pos z 2)
  ring
end w341306.w776185.w654583
theorem w341306.w776185.w398611 : w341306.w776185.w211864 → w341306.w776185.w099467 := fun h r => w341306.w776185.w654583.v537254 w341306.w776185.v821038 (h r).1 fun Y Z => ((h r).2 Y Z).1
