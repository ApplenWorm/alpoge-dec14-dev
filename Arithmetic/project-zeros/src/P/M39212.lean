module

public import Mathlib

@[expose] public section

namespace w357961

theorem w000981 (q : ℤ) :
    HasSum (fun ℓ : Nat.Primes => Real.log ℓ * padicValInt ℓ q) (Real.log |(q : ℝ)|) := by
  set n := q.natAbs
  have habs : |(q : ℝ)| = (n : ℝ) := by simp [n, Nat.cast_natAbs, Int.cast_abs]
  have w220495 : ∀ ℓ : Nat.Primes,
      Real.log ℓ * padicValInt ℓ q = (fun p : ℕ => (n.factorization p : ℝ) * Real.log p) ℓ := by
    intro ℓ
    have := Fact.mk ℓ.2
    simp [padicValInt, n, Nat.factorization_def _ ℓ.2, mul_comm]
  rw [habs, funext w220495]
  change HasSum ((fun p : ℕ => (n.factorization p : ℝ) * Real.log p) ∘ Subtype.val) _
  refine (Function.Injective.hasSum_iff Subtype.val_injective fun p hp => ?_).2 ?_
  · have : ¬ p.Prime := fun h => hp ⟨⟨p, h⟩, rfl⟩
    simp [Nat.factorization_eq_zero_of_not_prime _ this]
  · rw [Real.log_nat_eq_sum_factorization]
    exact hasSum_sum_of_ne_finset_zero fun p hp => by simp [Finsupp.notMem_support_iff.1 hp]

end w357961
