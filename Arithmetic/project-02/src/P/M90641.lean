import P.M14858

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

theorem w440435 : w933725 := by
  intro n D m w570428 w354734 sum w236842
  have cut : ∀ k ≤ n, ∑ i ∈ range k, m i + ∑ i ∈ Ico k n, m i = D ∧ k * ∑ i ∈ Ico k n, m i ≤ ∑ i ∈ range n, m i * i :=
    fun k hk => ⟨(sum_range_add_sum_Ico _ hk).trans sum, by
      rw [mul_sum, ← sum_range_add_sum_Ico _ hk]
      exact le_add_left (sum_le_sum fun i hi => mul_comm (m i) i ▸ Nat.mul_le_mul_right _ (mem_Ico.1 hi).1)⟩
  obtain ⟨a1, a2⟩ := cut 1 (by omega)
  rcases lt_or_ge D 10 with h | h
  · exact ⟨(Nat.mul_le_mul_right _ (by omega : n ≤ 2000)).trans (by omega), by omega⟩
  obtain ⟨k, w456038, w475049, w303567⟩ : ∃ k, 2 * k ≤ n ∧ 10 * k ≤ D ∧ n ≤ 400 * k := ⟨max 1 (n / 200), by omega⟩
  obtain ⟨w747348, w583709⟩ := cut k (by omega)
  have w462446 := sum_le_card_nsmul (range k) _ _ fun i _ => w236842 i
  rw [← mul_sum, card_range, smul_eq_mul] at w462446
  have w810668 := Nat.mul_le_mul_right D w456038
  have w623347 : 3 * ∑ i ∈ range k, m i ≤ 3 * k + 2 * D := le_of_mul_le_mul_left (a := n) (by linarith) (by omega)
  have w355749 : n * D ≤ 2000 * ∑ i ∈ range n, m i * i :=
    (Nat.mul_le_mul w303567 (by omega : D ≤ 5 * ∑ i ∈ Ico k n, m i)).trans (by linarith)
  refine ⟨(Nat.mul_le_mul_left n (by omega)).trans w355749, fun h => ?_⟩
  have := Nat.mul_le_mul_left n h
  omega

end w439130.w902588.w526801
