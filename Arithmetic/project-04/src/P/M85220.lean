import P.M15794

namespace w439130.w733592.w885212

open Polynomial

variable {k K E : Type} [Field k] [Field K] [Field E] [Algebra k E] [Algebra K E]

private theorem w001718 {y z : E} (hy : y ≠ 0) (hz : z ≠ 0) :
    w628129 k (y * z) = w628129 k y + w628129 k z := by
  simp only [w628129, Derivation.leibniz, smul_add, smul_smul, mul_inv_rev]
  rw [add_comm]
  congr 2 <;> field_simp

private theorem w918463 (O : ValuationSubring E) {T : Set E} {γ : E} (hγ : γ ≠ 0)
    (w054075 : w628129 k γ ∈ v922057 k O T) (n : ℕ) : w628129 k (γ ^ n) ∈ v922057 k O T := by
  induction n with
  | zero => simp [w628129]
  | succ n ih =>
    rw [pow_succ, w001718 (pow_ne_zero n hγ) hγ]
    exact add_mem ih w054075

private theorem w613861 (O : ValuationSubring E) {T : Set E} {x y : E}
    (hy : w628129 k y ∈ v922057 k O T) (w573381 : O.valuation y ≤ O.valuation x) :
    x⁻¹ • KaehlerDifferential.D k E y ∈ v922057 k O T := by
  have hD : KaehlerDifferential.D k E y = y • w628129 k y := by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    · rw [w628129, smul_smul, mul_inv_cancel₀ hy0, one_smul]
  have hO : x⁻¹ * y ∈ O := by
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [O.zero_mem]
    · rw [← O.valuation_le_one_iff, map_mul]
      calc O.valuation x⁻¹ * O.valuation y ≤ O.valuation x⁻¹ * O.valuation x := by gcongr
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  rw [hD, smul_smul]
  exact (v922057 k O T).smul_mem (⟨x⁻¹ * y, hO⟩ : O) hy

theorem w341613
    [FiniteDimensional K E] [IsGalois K E] (O : ValuationSubring E)
    (hσ : ∀ (σ : E ≃ₐ[K] E) x, σ x ∈ O ↔ x ∈ O)
    {γ : E} (hγ : γ ≠ 0) (hsep : ∀ σ : E ≃ₐ[K] E, σ γ = γ ∨ O.valuation (σ γ - γ) = O.valuation γ)
    {x : E} (hx : x ∈ IntermediateField.adjoin K {γ}) :
    w628129 k x ∈ v922057 k O (Set.range (algebraMap K E)) := by
  classical
  have hint : IsIntegral K γ := IsIntegral.of_finite K γ
  obtain ⟨q, w795580, rfl⟩ : ∃ q : K[X], q.natDegree < (minpoly K γ).natDegree ∧ aeval γ q = x := by
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨q₀, rfl⟩ := hx
    exact ⟨q₀ %ₘ minpoly K γ, natDegree_modByMonic_lt _ (minpoly.monic hint) (minpoly.ne_one K γ),
      aeval_modByMonic_eq_self_of_root (minpoly.aeval K γ)⟩
  obtain ⟨hcard, w432456, w651042, hS⟩ := w561870 O hσ hsep
  have hbound :
      ∀ j, O.valuation (algebraMap K E (q.coeff j) * γ ^ j) ≤ O.valuation (aeval γ q) := by
    intro j
    have h := w825277 O _ hγ w651042 hS
      (p := q.map (algebraMap K E)) (by rw [natDegree_map, hcard]; exact w795580)
      (M := O.valuation (aeval γ q)) ?_ j
    · rwa [coeff_map] at h
    · intro r hr
      obtain ⟨σ, rfl⟩ := w432456 r hr
      rw [eval_map_algebraMap, aeval_algHom_apply]
      exact (w055968 O σ (hσ σ) _).le
  have w054075 := w639689 (k := k) O hσ hγ hsep
  have hsum := aeval_eq_sum_range (p := q) γ
  simp_rw [Algebra.smul_def] at hsum
  rw [w628129]
  conv => enter [2, 2, 2]; rw [hsum]
  rw [map_sum, Finset.smul_sum]
  refine Submodule.sum_mem _ fun j _ => w613861 O ?_ (hsum ▸ hbound j)
  rcases eq_or_ne (q.coeff j) 0 with h0 | h0
  · simp [h0, w628129]
  · rw [w001718 ((_root_.map_ne_zero _).mpr h0) (pow_ne_zero j hγ)]
    exact add_mem (Submodule.subset_span ⟨_, ⟨q.coeff j, rfl⟩, rfl⟩) (w918463 O hγ w054075 j)

end w439130.w733592.w885212
