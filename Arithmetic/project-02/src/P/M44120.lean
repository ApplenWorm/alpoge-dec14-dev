import P.M94421

namespace w439130.v240138.w478512
namespace w810329

theorem v585129 {L : Type} [Field L] (U : ValuationSubring L) {n : ℕ} {B : Fin n → L} (h : B ≠ 0) {j : Fin n}
    (hj : ∀ j', U.valuation (B j') ≤ U.valuation (B j)) : 0 < U.valuation (B j) := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h
  exact ((Valuation.pos_iff _).2 ha).trans_le (hj a)

end w810329
open w810329

theorem w881868 (_h : w674407) : w841495 := by
  rintro L _ U n₁ n₂ k A B γ hk hB ⟨w586492, i, j, hi, hj, e⟩
  have w277002 := v585129 U hB hj
  refine ⟨?_, ?_⟩
  · rintro γ' ⟨-, i', j', hi', hj', e'⟩
    rw [le_antisymm (hi i') (hi' i), le_antisymm (hj j') (hj' j), e] at e'
    exact (pow_left_inj₀ zero_le zero_le hk.ne').1 (mul_right_cancel₀ w277002.ne' e')
  rintro n₃ n₄ k' A' B' γ' hk' hB' ⟨w606692, i', j', hi', hj', e'⟩
  have w334803 := v585129 U hB' hj'
  have key : U.valuation (A i) ^ k' * U.valuation (B' j') ^ k ≤ U.valuation (B j) ^ k' * U.valuation (A' i') ^ k ↔
      U.valuation γ ≤ U.valuation γ' := by
    rw [e, e', mul_pow, mul_pow, ← mul_assoc, mul_le_mul_iff_left₀ (pow_pos w334803 k), mul_comm,
      mul_le_mul_iff_right₀ (pow_pos w277002 k'), ← pow_mul, ← pow_mul, mul_comm k' k,
      pow_le_pow_iff_left₀ zero_le zero_le (mul_pos hk hk').ne']
  rw [← key]
  constructor
  · rintro ⟨j₀, i₀, H⟩
    obtain ⟨G, hG, w659517⟩ := H i j'
    have w781605 := congrArg U.valuation w659517
    simp only [one_mul, map_mul, map_pow] at w781605
    rw [w781605]
    refine (mul_le_of_le_one_left' ((U.valuation_le_one_iff G).2 hG)).trans ?_
    exact mul_le_mul' (pow_le_pow_left' (hj j₀) _) (pow_le_pow_left' (hi' i₀) _)
  · intro H
    have p : 0 < U.valuation (B j ^ k' * A' i' ^ k) := by
      rw [map_mul, map_pow, map_pow, e']
      exact mul_pos (pow_pos w277002 _) (pow_pos (mul_pos (pow_pos ((Valuation.pos_iff _).2 w606692) _) w334803) _)
    refine ⟨j, i', fun a b => ⟨A a ^ k' * B' b ^ k / (B j ^ k' * A' i' ^ k), ?_, ?_⟩⟩
    · refine (U.valuation_le_one_iff _).1 ?_
      rw [map_div₀, div_le_one₀ p]
      simp only [map_mul, map_pow]
      exact (mul_le_mul' (pow_le_pow_left' (hi a) _) (pow_le_pow_left' (hj' b) _)).trans H
    · rw [one_mul, div_mul_cancel₀ _ ((Valuation.pos_iff _).1 p)]

end w439130.v240138.w478512
