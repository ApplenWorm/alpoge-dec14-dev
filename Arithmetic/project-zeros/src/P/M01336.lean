module

public import P.M50414

@[expose] public section

namespace w920300.w700314

open w883580 w883580.Field.v690086 w920300.v850939

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

omit [IsGalois ℚ L] [Field F] [Fintype F] [DecidableEq F] in
theorem w400227 {ι : Type} [Fintype ι] [DecidableEq ι] (D : w939313 F) {w162143 K0 : ℕ} {η β₀ : ℝ}
    (w112801 : w929261 D w162143 K0 η β₀) (num : ι → ℕ) (w501155 : ι → (L ≃ₐ[ℚ] L)) (n : w351597 D num)
    (τ : L ≃ₐ[ℚ] L) (j : ℕ) : w464526 L D num w501155 w162143 n τ j ≤ num n.1 := by
  obtain ⟨k, a, r, t | t⟩ := n
  · by_cases hτ : τ = w501155 k
    · simp only [w464526, hτ, ↓reduceIte]
      exact w112801.w131021 _ _ _
    · simp only [w464526, hτ, ↓reduceIte]
      exact Nat.zero_le _
  · simp only [w464526]
    exact w112801.w102159 _ _ _ _

omit [IsGalois ℚ L] [Field F] [Fintype F] [DecidableEq F] in
theorem w747179 {ι : Type} [Fintype ι] [DecidableEq ι] (D : w939313 F) {w162143 K0 : ℕ} {η β₀ : ℝ}
    (w112801 : w929261 D w162143 K0 η β₀) (num : ι → ℕ) (w501155 : ι → (L ≃ₐ[ℚ] L)) (n : w351597 D num)
    (τ : L ≃ₐ[ℚ] L) {j : ℕ} (hj : w162143 ≤ j) : w464526 L D num w501155 w162143 n τ j = 0 := by
  obtain ⟨k, a, r, t | t⟩ := n
  · by_cases hτ : τ = w501155 k
    · simp only [w464526, hτ, ↓reduceIte, v952861]
      by_contra w713276
      have := (w112801.g_supp _ _ _ w713276).1
      omega
    · simp only [w464526, hτ, ↓reduceIte]
  · simp only [w464526, v952861]
    by_contra w713276
    have := (w112801.w045819 _ _ _ _ w713276).1
    omega

omit [IsGalois ℚ L] in
theorem w273969 {ι : Type} [Fintype ι] [DecidableEq ι] (D : w939313 F) (w162143 : ℕ) (η : ℝ)
    (w501155 : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) (τ : L ≃ₐ[ℚ] L) (u : ℝ) :
    0 ≤ w521461 L D w162143 η w501155 num start τ u := by
  unfold w521461 w577524
  apply Finset.sum_nonneg
  intro i _
  unfold w697876
  split_ifs
  · simp only [w056662]
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro y _
    generalize D.ρ (num i) y = o
    cases o <;> simp [w676364, w067000]
  · exact le_rfl

end w920300.w700314
