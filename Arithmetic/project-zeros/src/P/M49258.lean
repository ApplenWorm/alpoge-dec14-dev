module

public import P.M95856
public import P.M09036
public import P.M27845

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w010136
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem w831669 (E : w541013 L) (τ : L ≃ₐ[ℚ] L) (i F : ℕ) (τ' : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    E.v500975 (w637528 τ i F) τ' k μ =
      if τ' = τ ∧ i < E.w646443 ∧ k < F then (E.w317654 i).indicator 1 μ else 0 := by
  unfold w541013.v500975 w637528
  by_cases hτ : τ' = τ
  · by_cases hi : i < E.w646443
    · rw [Finset.sum_eq_single i]
      · by_cases hk : k < F <;> simp [hτ, hi, hk]
      · intro j _ hj
        simp [hj]
      · intro h
        exact absurd (Finset.mem_range.2 hi) h
    · rw [Finset.sum_eq_zero]
      · simp [hi]
      · intro j hj
        have hji : j ≠ i := fun h => hi (by rw [← h]; exact Finset.mem_range.1 hj)
        simp [hji]
  · rw [Finset.sum_eq_zero]
    · simp [hτ]
    · intro j _
      simp [hτ]

theorem w708085 (E : w541013 L) (f : w263970 L) (τ : L ≃ₐ[ℚ] L) (i : ℕ) (τ' : L ≃ₐ[ℚ] L) (k : ℕ)
    (μ : ℝ) : E.v500975 (w637528 τ i (f τ i)) τ' k μ ≤ E.v500975 f τ' k μ := by
  rw [w831669]
  by_cases hc : τ' = τ ∧ i < E.w646443 ∧ k < f τ i
  · rw [if_pos hc, hc.1]
    unfold w541013.v500975
    calc (E.w317654 i).indicator 1 μ
        = (fun j => if k < f τ j then (E.w317654 j).indicator (1 : ℝ → ℝ≥0) μ else 0) i := by
          simp [hc.2.2]
      _ ≤ _ := Finset.single_le_sum
          (f := fun j => if k < f τ j then (E.w317654 j).indicator (1 : ℝ → ℝ≥0) μ else 0)
          (fun _ _ => zero_le) (Finset.mem_range.2 hc.2.1)
  · rw [if_neg hc]
    exact zero_le

theorem w011289 (E : w541013 L) {m : ℕ} {f : w263970 L} (h : w354910.w662836 E.g m (E.v500975 f))
    (τ : L ≃ₐ[ℚ] L) (i : ℕ) : w354910.w662836 E.g m (E.v500975 (w637528 τ i (f τ i))) := by
  intro τ'
  obtain ⟨⟨-, -, -, hz⟩, -, h1⟩ := h τ'
  have hle := w708085 E f τ i τ'
  refine ⟨⟨?_, ⟨1, fun k μ => (hle k μ).trans (h1 k μ)⟩, ?_, ?_⟩, ⟨?_, ?_⟩,
    fun k μ => (hle k μ).trans (h1 k μ)⟩
  · intro k
    by_cases hc : τ' = τ ∧ i < E.w646443 ∧ k < f τ i
    · have hf : E.v500975 (w637528 τ i (f τ i)) τ' k = (E.w317654 i).indicator 1 :=
        funext fun μ => by rw [w831669, if_pos hc]
      rw [hf]
      exact measurable_const.indicator (w098739.w147858 E i)
    · have hf : E.v500975 (w637528 τ i (f τ i)) τ' k = 0 :=
        funext fun μ => by rw [w831669, if_neg hc]; rfl
      rw [hf]
      exact measurable_const
  · intro k μ
    rw [w831669, w831669]
    by_cases h2 : τ' = τ ∧ i < E.w646443 ∧ k + 1 < f τ i
    · rw [if_pos h2, if_pos ⟨h2.1, h2.2.1, (Nat.lt_succ_self k).trans h2.2.2⟩]
    · rw [if_neg h2]
      exact zero_le
  · intro k hk
    funext μ
    exact le_antisymm ((hle k μ).trans (congrFun (hz k hk) μ).le) (zero_le)
  · intro k t _ μ hμ μ' hμ'
    rw [w831669, w831669]
    by_cases hc : τ' = τ ∧ i < E.w646443 ∧ k < f τ i
    · rw [if_pos hc, if_pos hc]
      by_cases hti : t ∈ E.v205952 i
      · simp [Set.indicator_of_mem ((w098739.w362046 E hμ).2 hti),
          Set.indicator_of_mem ((w098739.w362046 E hμ').2 hti)]
      · simp [Set.indicator_of_notMem (fun h => hti ((w098739.w362046 E hμ).1 h)),
          Set.indicator_of_notMem (fun h => hti ((w098739.w362046 E hμ').1 h))]
    · rw [if_neg hc, if_neg hc]
  · intro k μ hμ
    rw [w831669]
    by_cases hc : τ' = τ ∧ i < E.w646443 ∧ k < f τ i
    · rw [if_pos hc]
      refine Set.indicator_of_notMem (fun hp => ?_) _
      simp only [w541013.w317654, Set.mem_iUnion, exists_prop] at hp
      obtain ⟨t, ht, hμt⟩ := hp
      exact hμ t (w098739.w750106 E ht hc.2.1) hμt
    · rw [if_neg hc]

end w920300.w541013.w010136

end
