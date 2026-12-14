module

public import P.M80458

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace w920300.w665938
open w920300.w541013

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : w541013 L) [DecidableEq (L ≃ₐ[ℚ] L)]

theorem w265549 {F F' : w263970 L} {τ : L ≃ₐ[ℚ] L} {j₁ : ℕ} (hj : j₁ < E.w646443)
    (hF : F' = Function.update F τ (Function.update (F τ) j₁ (F τ j₁ + 1))) (k : ℕ) (μ : ℝ) :
    E.v500975 F' τ k μ = E.v500975 F τ k μ + if k = F τ j₁ then (E.w317654 j₁).indicator 1 μ else 0 := by
  subst hF
  unfold w541013.v500975
  have hsum : (∑ j ∈ Finset.range E.w646443, if j = j₁ then
      (if k = F τ j₁ then (E.w317654 j₁).indicator (1 : ℝ → ℝ≥0) μ else 0) else 0) =
      if k = F τ j₁ then (E.w317654 j₁).indicator (1 : ℝ → ℝ≥0) μ else 0 := by
    rw [Finset.sum_ite_eq']
    simp [hj]
  rw [← hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Function.update_self]
  by_cases w610183 : j = j₁
  · subst w610183
    rw [Function.update_self, if_pos rfl]
    split_ifs <;> first | (exfalso; omega) | ring
  · rw [Function.update_of_ne w610183, if_neg w610183, add_zero]

theorem w259457 {F F' : w263970 L} {τ τ' : L ≃ₐ[ℚ] L} {j₁ : ℕ}
    (hF : F' = Function.update F τ (Function.update (F τ) j₁ (F τ j₁ + 1))) (h : τ' ≠ τ) :
    E.v500975 F' τ' = E.v500975 F τ' := by
  subst hF
  funext k μ
  unfold w541013.v500975
  rw [Function.update_of_ne h]

theorem w067476 {F F' : w263970 L} {τ : L ≃ₐ[ℚ] L} {j₁ : ℕ} (hj : j₁ < E.w646443)
    (hF : F' = Function.update F τ (Function.update (F τ) j₁ (F τ j₁ + 1))) (k : ℕ) (μ : ℝ) :
    E.v500975 F τ k μ ≤ E.v500975 F' τ k μ ∧ E.v500975 F' τ (k + 1) μ ≤ E.v500975 F τ k μ := by
  refine ⟨?_, ?_⟩
  · rw [w265549 E hj hF]
    exact le_self_add
  · subst hF
    unfold w541013.v500975
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Function.update_self]
    by_cases w610183 : j = j₁
    · subst w610183
      rw [Function.update_self]
      split_ifs <;> first | (exfalso; omega) | exact le_rfl | positivity
    · rw [Function.update_of_ne w610183]
      split_ifs <;> first | (exfalso; omega) | exact le_rfl | positivity

theorem w177017 {F F' : w263970 L} {τ : L ≃ₐ[ℚ] L} {j₁ : ℕ} (hj : j₁ < E.w646443)
    (hF : F' = Function.update F τ (Function.update (F τ) j₁ (F τ j₁ + 1))) {k : ℕ} {μ : ℝ}
    (h : (E.v500975 F' τ k μ : ℝ) - E.v500975 F τ k μ ≠ 0) :
    μ ∈ E.w317654 j₁ ∧ (E.v500975 F' τ k μ : ℝ) - E.v500975 F τ k μ = 1 := by
  rw [w265549 E hj hF] at h ⊢
  by_cases hk : k = F τ j₁
  · rw [if_pos hk] at h ⊢
    by_cases hμ : μ ∈ E.w317654 j₁
    · refine ⟨hμ, ?_⟩
      rw [Set.indicator_of_mem hμ]
      simp
    · exfalso
      apply h
      simp [hμ]
  · exfalso
    apply h
    rw [if_neg hk]
    simp

theorem w913774 {j : ℕ} {μ : ℝ} (h : μ ∈ E.w317654 j) :
    E.w368455 j ≤ μ ∧ μ ≤ E.w368455 j * Real.exp E.w348346 := by
  simp only [w541013.w317654, Set.mem_iUnion, exists_prop] at h
  obtain ⟨t, ht, hμ⟩ := h
  simp only [w541013.v205952, Finset.mem_Ico] at ht
  have hη := E.g.w890138
  have hβ := E.g.w751549
  obtain ⟨h1, h2⟩ := hμ
  refine ⟨le_trans ?_ h1.le, le_trans h2 ?_⟩
  · unfold w541013.w368455
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le
    have w268762 : ((j : ℝ) * E.N₁) ≤ t := by exact_mod_cast ht.1
    exact mul_le_mul_of_nonneg_right w268762 hη.le
  · have hM : t + 2 ≤ (j + 1) * E.N₁ := by
      have h' := ht.2
      generalize (j + 1) * E.N₁ = M at h' ⊢
      omega
    have hM' : (t : ℝ) + 2 ≤ ((j : ℝ) + 1) * E.N₁ := by exact_mod_cast hM
    unfold w541013.w368455 w541013.w348346
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le
    nlinarith [mul_le_mul_of_nonneg_right hM' hη.le]

end w920300.w665938

end
