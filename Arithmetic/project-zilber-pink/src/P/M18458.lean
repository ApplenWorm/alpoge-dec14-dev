import P.M92620

open scoped BigOperators
noncomputable section
namespace w439130.w906888.v602443.w961244
open w357961 NumberField w439130.w906888

namespace w132129

theorem w379824 (n : ℕ) :
    Real.log n = ∑ ℓ ∈ w075803.v232698.v928440 n, Real.log ℓ * (padicValNat ℓ n : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have h := Finset.sum_subtype_of_mem (fun p : ℕ => Real.log p * (padicValNat p n : ℝ))
    fun p (hp : p ∈ n.primeFactors) => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans (Finset.sum_congr rfl fun p hp => ?_) h.symm
  rw [Nat.factorization_def n (Nat.prime_of_mem_primeFactors hp), mul_comm]

theorem w660289 (p : ℕ) (z : ℤ) : padicValInt p z = padicValNat p z.natAbs := rfl

theorem w727703 {z : ℤ} (hz : z ≠ 0) : v023688 z = Real.log z.natAbs := by
  have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  simp only [v023688, max_eq_right h1, Nat.cast_natAbs, Int.cast_abs]

end w132129

open w132129 in
theorem w698540 : w132129 := by
  intro F _ _ q a ha
  have hz : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
  have hn : (Algebra.norm ℤ a).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have w463900 : w370835 a = ∑ ℓ ∈ w075803.v232698.v928440 (Algebra.norm ℤ a).natAbs,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) := by
    rw [w370835, w727703 hz, w379824, Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [w660289, mul_div_assoc]
  refine ⟨w463900, ?_⟩
  rw [w691912, w463900]
  by_cases hq : q ∈ w075803.v232698.v928440 (Algebra.norm ℤ a).natAbs
  · rw [Finset.sum_erase_eq_sub hq, mul_comm]
  · have w573381 : padicValInt q (Algebra.norm ℤ a) = 0 := by
      rw [w660289]
      refine padicValNat.eq_zero_of_not_dvd fun hd => hq ?_
      refine Finset.mem_subtype.mpr ?_
      exact Nat.mem_primeFactors.mpr ⟨q.2, hd, hn⟩
    rw [Finset.erase_eq_of_notMem hq, w573381]
    simp

end w439130.w906888.v602443.w961244
