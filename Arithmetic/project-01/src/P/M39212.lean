module

public import Mathlib

@[expose] public section

namespace w357961

theorem w000981 (q : ℤ) :
    HasSum (fun ℓ : Nat.Primes => Real.log ℓ * padicValInt ℓ q) (Real.log |(q : ℝ)|) := by
  have h : HasSum (fun p : ℕ => (q.natAbs.factorization p : ℝ) * Real.log p) (Real.log |(q : ℝ)|) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs, Real.log_nat_eq_sum_factorization]
    exact hasSum_sum_of_ne_finset_zero fun p hp => by rw [Finsupp.notMem_support_iff.1 hp]; simp
  have h' := (hasSum_subtype_iff_of_support_subset (s := {p | p.Prime}) fun p hp => by
    by_contra hpr
    exact hp (by simp [Nat.factorization_eq_zero_of_not_prime _ hpr])).2 h
  refine HasSum.congr_fun h' fun ℓ => ?_
  rw [padicValInt, ← Nat.factorization_def _ ℓ.2, mul_comm]
  rfl

end w357961
