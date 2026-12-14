module
public import Mathlib

@[expose] public section

namespace w387988.w898504.w053390
open Finset

theorem v133787 (R r : ℕ) (a Z : ℤ) :
    #((range R).filter fun j : ℕ => a + (j : ℤ) < Z ∧ Z ≤ a + (j : ℤ) + r) ≤ r := by
  calc #((range R).filter fun j : ℕ => a + (j : ℤ) < Z ∧ Z ≤ a + (j : ℤ) + r) ≤ #(range r) := by
        refine Finset.card_le_card_of_injOn (fun j : ℕ => (Z - a - (j : ℤ) - 1).toNat) ?_ ?_
        · intro j hj
          simp at hj ⊢
          omega
        · intro j hj k hk h
          simp at hj hk h
          omega
    _ = r := Finset.card_range r

end w387988.w898504.w053390
