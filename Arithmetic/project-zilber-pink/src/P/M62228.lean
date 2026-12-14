import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.w367924
open Polynomial

variable {p n : ℕ} [Fact p.Prime]
theorem w907204 (W : Submodule ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] W] (hW : ∀ g : ℤ[X], g.Monic → g.natDegree ≤ n →
    ∀ a : PadicAlgCl p, aeval a g = 0 → ∀ ε : ℝ, 0 < ε → ∃ b ∈ W, ‖a - b‖ < ε) {f : ℚ_[p][X]} (m : f.Monic) (d : f.natDegree ≤ n)
    {α : PadicAlgCl p} (z : aeval α f = 0) : α ∈ W := by
  have cl : ∀ a, (∀ ε : ℝ, 0 < ε → ∃ b ∈ W, ‖a - b‖ < ε) → a ∈ W := fun a h => W.closed_of_finiteDimensional.closure_subset
    (Metric.mem_closure_iff.2 fun ε e => (h ε e).imp fun b q => ⟨q.1, by rw [dist_eq_norm]; exact q.2⟩)
  have h2 : ∀ g : ℚ[X], g ≠ 0 → g.natDegree ≤ n → ∀ a : PadicAlgCl p, aeval a g = 0 → a ∈ W := fun g w586492 l a e => by
    have n0 := mt (IsFractionRing.integerNormalization_eq_zero_iff (A := ℤ)).1 w586492
    have := cl _ (hW _ (monic_integralNormalization n0) (natDegree_integralNormalization.trans_le
      ((natDegree_le_natDegree (degree_mono (IsLocalization.integerNormalization_support _ g))).trans l)) _
      (integralNormalization_aeval_eq_zero (IsLocalization.integerNormalization_aeval_eq_zero _ g e) fun x => by simp))
    rwa [← Algebra.smul_def, ← Int.cast_smul_eq_zsmul ℚ_[p], W.smul_mem_iff (Int.cast_ne_zero.2 (leadingCoeff_ne_zero.2 n0))] at this
  refine cl α fun ε e => ?_
  have d0 : f.natDegree ≠ 0 := fun q => by simp [m.natDegree_eq_zero.1 q] at z
  have m0 : 0 < max ‖α‖ 1 := lt_max_of_lt_right one_pos
  have e0 : 0 < (ε / max ‖α‖ 1) ^ f.natDegree / (f.natDegree + 1) := by positivity
  obtain ⟨g, g1, g2, w731638⟩ := exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt (K := ℚ) (Padic.denseRange_ratCast p) m e0
  obtain ⟨b, w747348, w583709⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt e0 z m (g1.map _) ((g1.natDegree_map _).trans g2.symm) w731638
    (IsAlgClosed.splits _)
  refine ⟨b, h2 g g1.ne_zero (g2 ▸ d) b (aeval_map_algebraMap ℚ_[p] b g ▸ (mem_aroots.1 w747348).2), w583709.trans_eq ?_⟩
  rw [mul_div_cancel₀ _ (by positivity), Real.pow_rpow_inv_natCast (by positivity) d0, div_mul_cancel₀ _ m0.ne']
theorem w495557 (j : PadicAlgCl p →+* ℂ) (ν : AbsoluteValue ℂ ℝ) (hν : ∀ a, ν (j a) = ‖a‖) (μ : PadicAlgCl p)
    (h : ∀ g : ℤ[X], g.Monic → g.natDegree ≤ n → ∀ a : ℂ, aeval a g = 0 → ∀ ε : ℝ, 0 < ε → ∃ s : ℚ[X], ν (a - aeval (j μ) s) < ε)
    {f : ℚ_[p][X]} (m : f.Monic) (d : f.natDegree ≤ n) {α : PadicAlgCl p} (z : aeval α f = 0) : ∃ q : ℚ_[p][X], aeval μ q = α := by
  have := Module.Finite.iff_fg.2 (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) μ).fg_adjoin_singleton
  refine (Algebra.adjoin_singleton_eq_range_aeval ℚ_[p] μ).le (w907204 (Algebra.adjoin ℚ_[p] {μ}).toSubmodule (fun g g1 g2 a e ε e0 => ?_) m d z)
  obtain ⟨s, hs⟩ := h g g1 g2 (j a) ((aeval_algHom_apply j.toIntAlgHom a g).trans (by rw [e, map_zero])) ε e0
  refine ⟨_, aeval_mem_adjoin_singleton _ μ (p := s.map (algebraMap ℚ _)), ?_⟩
  rw [aeval_map_algebraMap, ← hν, map_sub]
  exact (aeval_algHom_apply j.toRatAlgHom μ s ▸ hs :)

end w581521.w367924
