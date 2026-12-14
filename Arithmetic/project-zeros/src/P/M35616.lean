module

public import P.M65761
public import P.M09036
public import P.M09873
public import P.M04793

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : w541013 L)

theorem w375140 (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) {m F : ℕ} (hF : F ≤ m) (h0 : ∀ V j, 0 ≤ σ V j)
    (h1 : ∀ V j, σ V j ≤ E.A) :
    (E.A : ℝ) * w850857 m (E.w740982 (E.w409180 σ F)) = ∑ V ∈ E.v908082, E.w348346 * ∑ j ∈ Finset.range F, σ V j := by
  classical
  have hind : ∀ j μ, (E.w317654 j).indicator (1 : ℝ → ℝ) μ =
      ∑ t ∈ E.v205952 j, (E.g.w158275 t).indicator (1 : ℝ → ℝ) μ := by
    intro j μ
    by_cases h : μ ∈ E.w317654 j
    · obtain ⟨t, ht, hμt⟩ : ∃ t ∈ E.v205952 j, μ ∈ E.g.w158275 t := by
        simpa [w317654] using h
      rw [Set.indicator_of_mem h, Finset.sum_eq_single t (fun t' _ ht' => Set.indicator_of_notMem
        (Set.disjoint_left.1 (w566519.w706957 _ ht'.symm) hμt) _) (fun h' => absurd ht h'),
        Set.indicator_of_mem hμt]
    · rw [Set.indicator_of_notMem h]
      refine (Finset.sum_eq_zero fun t ht => Set.indicator_of_notMem (fun hμ => h ?_) _).symm
      simp only [w317654, Set.mem_iUnion]
      exact ⟨t, ht, hμ⟩
  have hcard : ∀ j, ((E.v205952 j).card : ℝ) = (E.N₁ : ℝ) - 1 := by
    intro j
    have h2 := E.w477225
    have e : (j + 1) * E.N₁ - 1 - j * E.N₁ = E.N₁ - 1 := by rw [Nat.add_mul, one_mul]; omega
    rw [v205952, Nat.card_Ico, e, Nat.cast_sub (by omega), Nat.cast_one]
  have w458778 : ∀ j, IntegrableOn (fun μ : ℝ => (E.w317654 j).indicator (1 : ℝ → ℝ) μ / μ) (Set.Ioi 0) := by
    intro j
    simp_rw [hind, Finset.sum_div]
    exact integrable_finset_sum _ fun t _ => w015655.w504552 E.g t
  have w347990 : ∀ j, ∫ μ in Set.Ioi (0 : ℝ), (E.w317654 j).indicator (1 : ℝ → ℝ) μ / μ = E.w348346 := by
    intro j
    simp_rw [hind, Finset.sum_div]
    rw [integral_finsetSum _ fun t _ => w015655.w504552 E.g t]
    simp_rw [w015655.w874096]
    rw [Finset.sum_const, nsmul_eq_mul, hcard, w348346]
  have w054073 : ∀ τ k, ∫ μ in Set.Ioi (0 : ℝ), ((E.w740982 (E.w409180 σ F) τ k μ : ℝ≥0) : ℝ) / μ =
      ∑ j ∈ Finset.range E.w646443, (E.w409180 σ F τ j k : ℝ) * E.w348346 := by
    intro τ k
    have h : (fun μ : ℝ => ((E.w740982 (E.w409180 σ F) τ k μ : ℝ≥0) : ℝ) / μ) = fun μ =>
        ∑ j ∈ Finset.range E.w646443, (E.w409180 σ F τ j k : ℝ) * ((E.w317654 j).indicator (1 : ℝ → ℝ) μ / μ) := by
      funext μ
      simp only [w740982, NNReal.coe_sum, NNReal.coe_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [w015655.w093750, mul_div_assoc]
    rw [h, integral_finsetSum _ fun j _ => (w458778 j).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, w347990]
  have hθ : ∀ τ j k, (E.A : ℝ) * (E.w409180 σ F τ j k : ℝ) =
      if j < E.w646443 ∧ E.w889942 (τ, j) = (τ, j) ∧ k < F then σ (τ, j) k else 0 := by
    intro τ j k
    unfold w409180
    split_ifs with h
    · rw [Real.coe_toNNReal _ (div_nonneg (h0 _ _) E.A.coe_nonneg)]
      rcases eq_or_ne (E.A : ℝ) 0 with hA | hA
      · have w860464 := h1 (τ, j) k
        rw [hA] at w860464 ⊢
        rw [zero_mul]
        linarith [h0 (τ, j) k]
      · field_simp
    · simp
  have hfix : ∀ x : (L ≃ₐ[ℚ] L) × ℕ, x.2 < E.w646443 →
      E.w889942 (E.w889942 x) = E.w889942 x ∧ (E.w889942 x).2 < E.w646443 := by
    rintro ⟨τ', j'⟩ hj'
    have hm := E.w132638
    have h1 := Nat.mod_add_div (E.w646443 - 1 - j') E.m₁
    have h2 := Nat.mod_lt (E.w646443 - 1 - j') (by omega : 0 < E.m₁)
    rw [mul_comm] at h1
    have w532320 : (E.w646443 - 1 - (j' + (E.w646443 - 1 - j') / E.m₁ * E.m₁)) / E.m₁ = 0 :=
      Nat.div_eq_of_lt (by simp only at hj'; omega)
    refine ⟨?_, ?_⟩
    · show (E.w196953⁻¹ ^ ((E.w646443 - 1 - (j' + (E.w646443 - 1 - j') / E.m₁ * E.m₁)) / E.m₁) *
          (E.w196953⁻¹ ^ ((E.w646443 - 1 - j') / E.m₁) * τ'),
          j' + (E.w646443 - 1 - j') / E.m₁ * E.m₁ + (E.w646443 - 1 - (j' + (E.w646443 - 1 - j') / E.m₁ * E.m₁)) / E.m₁ * E.m₁) =
        (E.w196953⁻¹ ^ ((E.w646443 - 1 - j') / E.m₁) * τ', j' + (E.w646443 - 1 - j') / E.m₁ * E.m₁)
      rw [w532320, pow_zero, one_mul, zero_mul, add_zero]
    · show j' + (E.w646443 - 1 - j') / E.m₁ * E.m₁ < E.w646443
      simp only at hj'
      omega
  have w927450 : E.v908082 = (Finset.univ ×ˢ Finset.range E.w646443).filter (fun x => E.w889942 x = x) := by
    ext x
    simp only [v908082, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_range]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(hfix y hy).2, (hfix y hy).1⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨x, hx, hx'⟩
  unfold w850857 w604244
  simp_rw [w054073]
  rw [w927450, Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp_rw [Finset.mul_sum, ← mul_assoc, hθ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < E.w646443 := Finset.mem_range.1 hj
  by_cases ht : E.w889942 (τ, j) = (τ, j)
  · simp only [hj', ht, true_and, if_true, ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    have e : (Finset.range m).filter (· < F) = Finset.range F := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [e]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · simp [ht]

end w920300.w541013

end
