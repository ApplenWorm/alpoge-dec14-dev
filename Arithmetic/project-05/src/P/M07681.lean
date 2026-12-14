module
public import P.M72557

@[expose] public section

noncomputable section
namespace w439130.v875870.w182755
open w351061 NumberField Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v518328

theorem w369968 {K L : Type} [Field K] [Field L] (f : K →+* L) (O : ValuationSubring L) (x : K) :
    1 ≤ (O.comap f).valuation x ↔ 1 ≤ O.valuation (f x) := by
  by_cases hx : x = 0
  · subst hx
    simp
  have h1 : (O.comap f).valuation x ≠ 0 := by simpa using hx
  have h2 : O.valuation (f x) ≠ 0 := by simpa using hx
  rw [← inv_le_one₀ (zero_lt_iff.2 h1), ← inv_le_one₀ (zero_lt_iff.2 h2), ← map_inv₀, ← map_inv₀, ValuationSubring.valuation_le_one_iff,
    ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap, map_inv₀]

theorem w976990 {K α β : Type} [Field K] [CharZero K] (a : α → K) (b : β → K)
    (c : ℚ) (hc : c ≠ 0) (h : ∀ O : ValuationSubring K, w032380 O a → ∃ j, 1 ≤ O.valuation (b j))
    (O : ValuationSubring (AlgebraicClosure K)) (w005080 : ∀ q : ℚ, (q : AlgebraicClosure K) ∈ O)
    (ha : ∀ i, algebraMap K (AlgebraicClosure K) (a i * c) ∈ O) :
    ∃ j, 1 ≤ O.valuation (algebraMap K (AlgebraicClosure K) (b j)) := by
  have hO : w032380 (O.comap (algebraMap K (AlgebraicClosure K))) a := by
    refine ⟨fun q => ?_, fun i => ?_⟩
    · rw [ValuationSubring.mem_comap, map_ratCast]
      exact w005080 q
    · have hai : algebraMap K (AlgebraicClosure K) (a i) =
          algebraMap K (AlgebraicClosure K) (a i * c) * algebraMap K (AlgebraicClosure K) ((c⁻¹ : ℚ) : K) := by
        rw [← map_mul, mul_assoc, Rat.cast_inv, mul_inv_cancel₀ (Rat.cast_ne_zero.2 hc), mul_one]
      rw [ValuationSubring.mem_comap, hai]
      refine O.mul_mem _ _ (ha i) ?_
      rw [map_ratCast]
      exact w005080 _
  obtain ⟨j, hj⟩ := h _ hO
  exact ⟨j, (w369968 _ O (b j)).1 hj⟩

end w439130.v875870.w182755
