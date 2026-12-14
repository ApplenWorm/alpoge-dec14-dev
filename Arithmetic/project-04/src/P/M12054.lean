import P.M96061

namespace w439130.w733592.w885212

variable {K E : Type} [Field K] [Field E] [Algebra K E]

private theorem w321755 (O : ValuationSubring E) (τ : E ≃ₐ[K] E)
    (hτ : ∀ x, τ x ∈ O ↔ x ∈ O) (a b : E) :
    O.valuation (τ a) ≤ O.valuation (τ b) ↔ O.valuation a ≤ O.valuation b := by
  have h1 : ∀ c d : E, d ≠ 0 → (O.valuation c ≤ O.valuation d ↔ c / d ∈ O) := fun c d hd => by
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀, div_le_one₀ (O.valuation.pos_iff.mpr hd)]
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have hb' : τ b ≠ 0 := by simpa using hb
    rw [h1 _ _ hb', h1 _ _ hb, ← map_div₀, hτ]

private theorem w715052 (O : ValuationSubring E) (τ : E ≃ₐ[K] E)
    (hτ : ∀ x, τ x ∈ O ↔ x ∈ O) (a b : E) :
    O.valuation (τ a) < O.valuation (τ b) ↔ O.valuation a < O.valuation b := by
  rw [← not_le, ← not_le, w321755 O τ hτ]

theorem w055968 [FiniteDimensional K E] (O : ValuationSubring E) (σ : E ≃ₐ[K] E)
    (hσ : ∀ x, σ x ∈ O ↔ x ∈ O) (x : E) : O.valuation (σ x) = O.valuation x := by
  have w462571 : ∀ n : ℕ, ∀ y, (σ ^ n) y ∈ O ↔ y ∈ O := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro y; rw [pow_succ, AlgEquiv.mul_apply, ih, hσ]
  have w424931 : ∀ n : ℕ, (σ ^ (n + 1)) x = (σ ^ n) (σ x) := fun n => by
    rw [pow_succ, AlgEquiv.mul_apply]
  have hper : (σ ^ orderOf σ) x = x := by rw [pow_orderOf_eq_one]; rfl
  have hpos : 0 < orderOf σ := orderOf_pos σ
  refine le_antisymm (not_lt.mp fun h => ?_) (not_lt.mp fun h => ?_)
  · have hm : StrictMono fun n : ℕ => O.valuation ((σ ^ n) x) :=
      strictMono_nat_of_lt_succ fun n => by
      simp only [w424931]
      exact (w715052 O _ (w462571 n) _ _).mpr h
    have := hm hpos
    simp only [hper, pow_zero, AlgEquiv.one_apply] at this
    exact lt_irrefl _ this
  · have hm : StrictAnti fun n : ℕ => O.valuation ((σ ^ n) x) :=
      strictAnti_nat_of_succ_lt fun n => by
      simp only [w424931]
      exact (w715052 O _ (w462571 n) _ _).mpr h
    have := hm hpos
    simp only [hper, pow_zero, AlgEquiv.one_apply] at this
    exact lt_irrefl _ this

end w439130.w733592.w885212
