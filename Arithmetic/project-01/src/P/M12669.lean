module

public import Mathlib

@[expose] public section

open Finset
namespace w357961.v174784.w495053
variable {Q A : Type} [Fintype Q] [DecidableEq Q] [Fintype A]

theorem w634493 (q : Q) (f : (Q → A) → ℝ) :
    ∑ z : Q → A, ∑ a, f (Function.update z q a) = Fintype.card A * ∑ z, f z := by
  have inv : Function.Involutive fun p : (Q → A) × A => (Function.update p.1 q p.2, p.1 q) := fun p => by simp
  rw [← Fintype.sum_prod_type', ← inv.bijective.sum_comp, Fintype.sum_prod_type]
  simp [mul_sum]

theorem w289741 (w499190 : Q → ℕ) (P : Q → (Q → A) → ℝ) {c : ℝ} (hc : 0 ≤ c) (h0 : ∀ q z, 0 ≤ P q z)
    (w578199 : ∀ q q' z a, q' ≠ q → w499190 q ≤ w499190 q' → P q (Function.update z q' a) = P q z)
    (hsum : ∀ q z, ∑ a, P q (Function.update z q a) ≤ c) : ∑ z, ∏ q, P q z ≤ c ^ Fintype.card Q := by
  have key : ∀ s : Finset Q, (Fintype.card A : ℝ) ^ #s * ∑ z, ∏ q ∈ s, P q z ≤
      c ^ #s * Fintype.card (Q → A) := fun s => by
    induction s using Finset.induction_on_max_value w499190 with
    | empty => simp
    | insert q s hq hmax ih =>
      have step : (Fintype.card A : ℝ) * ∑ z, ∏ q' ∈ insert q s, P q' z ≤ c * ∑ z, ∏ q' ∈ s, P q' z := by
        rw [← w634493 q, mul_sum]
        refine sum_le_sum fun z _ => ?_
        have w220781 (a : A) : ∏ q' ∈ s, P q' (Function.update z q a) = ∏ q' ∈ s, P q' z :=
          prod_congr rfl fun q' hq' => w578199 q' q z a (ne_of_mem_of_not_mem hq' hq).symm (hmax q' hq')
        simp only [prod_insert hq, w220781, ← sum_mul]
        exact mul_le_mul_of_nonneg_right (hsum q z) (prod_nonneg fun _ _ => h0 _ _)
      rw [card_insert_of_notMem hq, pow_succ, pow_succ', mul_assoc, mul_assoc]
      refine (mul_le_mul_of_nonneg_left step (by positivity)).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left ih hc
  rcases isEmpty_or_nonempty (Q → A) with _ | _
  · simpa using pow_nonneg hc _
  have hpos : (0 : ℝ) < Fintype.card (Q → A) := by exact_mod_cast Fintype.card_pos
  have := key univ
  rw [card_univ, ← Nat.cast_pow, ← Fintype.card_fun, mul_comm] at this
  exact le_of_mul_le_mul_right this hpos

end w357961.v174784.w495053
