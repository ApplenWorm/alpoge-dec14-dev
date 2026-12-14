module
public import P.M94392

@[expose] public section

namespace w439130.w409989

open w351061 w387988

theorem w712168 : w145154 := by
  intro m
  have hsub : m.primeFactors ⊆ (Finset.range (w345509 m + 1)).filter Nat.Prime := by
    intro p hp
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le ?_), Nat.prime_of_mem_primeFactors hp⟩
    exact Finset.le_sup (f := id) hp
  calc w856042 m = ∏ p ∈ m.primeFactors, p := rfl
    _ ≤ ∏ p ∈ (Finset.range (w345509 m + 1)).filter Nat.Prime, p :=
      Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ => (Finset.mem_filter.1 hp).2.one_le
    _ = primorial (w345509 m) := rfl
    _ ≤ 4 ^ w345509 m := primorial_le_four_pow _

end w439130.w409989
