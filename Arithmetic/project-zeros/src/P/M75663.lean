module

public import P.M11702

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w481474
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : w541013 L)

theorem w116781 (m : ℕ) (v : w556548 L) {A : Finset ((L ≃ₐ[ℚ] L) × ℕ)} {V : (L ≃ₐ[ℚ] L) × ℕ}
    (hV : V ∉ A) : w979548 m (E.w740982 (w418194 E v A)) (E.w740982 (E.w336639 v V)) = 0 := by
  classical
  have w730263 : ∀ {i i' : ℕ}, i < i' → ∀ μ, μ ∈ E.g.w158275 i → μ ∈ E.g.w158275 i' → False := by
    intro i i' h μ hμ hμ'
    simp only [w566519.w158275, Set.mem_Ioc] at hμ hμ'
    have hii : (i : ℝ) + 1 ≤ i' := by exact_mod_cast h
    have hle : ((i : ℝ) + 1) * E.g.η ≤ (i' : ℝ) * E.g.η :=
      mul_le_mul_of_nonneg_right hii E.g.w890138.le
    have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) E.g.w751549.le
    linarith [hμ.2, hμ'.1]
  have hdisj : ∀ {j j' : ℕ}, j ≠ j' → ∀ μ, μ ∈ E.w317654 j → μ ∈ E.w317654 j' → False := by
    intro j j' w610183 μ hμ hμ'
    simp only [w541013.w317654, Set.mem_iUnion] at hμ hμ'
    obtain ⟨t, ht, hμt⟩ := hμ
    obtain ⟨t', ht', w693231⟩ := hμ'
    rcases lt_trichotomy t t' with h | rfl | h
    · exact w730263 h μ hμt w693231
    · simp only [w541013.v205952, Finset.mem_Ico] at ht ht'
      rcases Nat.lt_or_gt_of_ne w610183 with h | h
      · have : (j + 1) * E.N₁ ≤ j' * E.N₁ := Nat.mul_le_mul_right _ h
        omega
      · have : (j' + 1) * E.N₁ ≤ j * E.N₁ := Nat.mul_le_mul_right _ h
        omega
    · exact w730263 h μ w693231 hμt
  have w167635 : ∀ τ k μ, E.w740982 (w418194 E v A) τ k μ * E.w740982 (E.w336639 v V) τ k μ = 0 := by
    intro τ k μ
    simp only [w541013.w740982, w418194, w541013.w336639]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ => ?_
    by_cases w610183 : j = j'
    · subst w610183
      by_cases hA : E.w889942 (τ, j) ∈ A
      · have w713276 : E.w889942 (τ, j) ≠ V := fun h => hV (h ▸ hA)
        simp [w713276]
      · simp [hA]
    · by_cases hμ : μ ∈ E.w317654 j
      · by_cases hμ' : μ ∈ E.w317654 j'
        · exact (hdisj w610183 μ hμ hμ').elim
        · simp [Set.indicator, hμ']
      · simp [Set.indicator, hμ]
  unfold w979548 w081091
  refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun k _ => ?_
  have hz : ∀ μ : ℝ, ((E.w740982 (w418194 E v A) τ k μ : ℝ) * (E.w740982 (E.w336639 v V) τ k μ : ℝ)) / μ = 0 := by
    intro μ
    rw [← NNReal.coe_mul, w167635, NNReal.coe_zero, zero_div]
  simp only [hz, MeasureTheory.integral_zero]

end w920300.w541013.w481474

end
