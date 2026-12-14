module

public import Mathlib

@[expose] public section

open Finset
open scoped BigOperators
namespace w357961.w080701.w816080

theorem w013898 {ι : Type*} (s : Finset ι) (u : ι → ℝ) (hu : ∀ i ∈ s, 0 ≤ u i) {a M : ℝ} (ha : 0 ≤ a)
    (hM : 0 ≤ M) (h : ∑ i ∈ s, u i ≤ a * M) : ((s.filter fun i => a < u i).card : ℝ) ≤ M := by
  set T := s.filter fun i => a < u i
  rcases T.eq_empty_or_nonempty with hT | hT
  · simpa [hT] using hM
  have h1 : ∑ _i ∈ T, a < ∑ i ∈ T, u i := sum_lt_sum_of_nonempty hT fun i hi => (mem_filter.1 hi).2
  have h2 : ∑ i ∈ T, u i ≤ ∑ i ∈ s, u i :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => hu i hi
  rw [sum_const, nsmul_eq_mul, mul_comm] at h1
  exact (lt_of_mul_lt_mul_left (h1.trans_le (h2.trans h)) ha).le

theorem w053945 {Θ : Type*} [Fintype Θ] [Nonempty Θ] (u : Θ → ℝ) (hu : ∀ θ, 0 ≤ u θ) {A : ℝ}
    (hA : (𝔼 θ, u θ) ≤ A) : ((univ.filter fun θ => 3 * A < u θ).card : ℝ) ≤ Fintype.card Θ / 3 := by
  have w671926 : 0 ≤ A := (expect_nonneg fun θ _ => hu θ).trans hA
  have hN : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  refine w013898 _ u (fun θ _ => hu θ) (by positivity) (by positivity) ?_
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ hN] at hA
  linarith

theorem w869970 {Θ : Type*} [Fintype Θ] [Nonempty Θ] (u v : Θ → ℝ) (hu : ∀ θ, 0 ≤ u θ)
    (w573381 : ∀ θ, 0 ≤ v θ) {A B : ℝ} (hA : (𝔼 θ, u θ) ≤ A) (hB : (𝔼 θ, v θ) ≤ B) :
    ∃ θ, u θ ≤ 3 * A ∧ v θ ≤ 3 * B := by
  classical
  by_contra hno
  have hcover : (univ : Finset Θ) ⊆ (univ.filter fun θ => 3 * A < u θ) ∪ univ.filter fun θ => 3 * B < v θ := by
    intro θ _
    simp only [mem_union, mem_filter, mem_univ, true_and]
    by_contra h
    exact hno ⟨θ, by simpa [not_or] using h⟩
  have hcard : (Fintype.card Θ : ℝ) ≤ ((univ.filter fun θ => 3 * A < u θ).card : ℝ) +
      ((univ.filter fun θ => 3 * B < v θ).card : ℝ) := by
    exact_mod_cast (card_le_card hcover).trans (card_union_le _ _)
  have hN : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  linarith [w053945 u hu hA, w053945 v w573381 hB]

theorem w267459 {m : ℕ} (hm : m ≠ 0) : (m.primeFactors.card : ℝ) ≤ 2 * Real.log m := by
  have h1 : 2 ^ m.primeFactors.card ≤ m :=
    (pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le).trans
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m))
  have h2 : (2 : ℝ) ^ m.primeFactors.card ≤ m := by exact_mod_cast h1
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h3
  have h4 : (0 : ℝ) ≤ m.primeFactors.card := Nat.cast_nonneg _
  nlinarith [Real.log_two_gt_d9]

end w357961.w080701.w816080
