module

public import P.M57794

@[expose] public section

noncomputable section
open Polynomial
open scoped BigOperators NumberField

namespace w920300.v493898.w704916.w760403

open w357961 w883580 w883580.Field w903466 w920300.v493898.w704916
variable {L : Type} [Field L] [NumberField L]

theorem w997453 (a c : 𝓞 L) (Q : (𝓞 L)[X]) (N : ℕ) (hQ : Q.natDegree ≤ N) (p : L × L) :
    w009707 ((C a * X + C c) * Q) (N + 1) p = ((a : L) * p.1 + (c : L) * p.2) * w009707 Q N p := by
  unfold w009707
  have e1 : ∀ i, ((((C a * X + C c) * Q).coeff i : 𝓞 L) : L) =
      (a : L) * (((X * Q).coeff i : 𝓞 L) : L) + (c : L) * ((Q.coeff i : 𝓞 L) : L) := by
    intro i
    rw [add_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_C_mul]
    push_cast; ring
  simp_rw [e1, add_mul, Finset.sum_add_distrib]
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_range_succ', coeff_X_mul_zero]
    simp only [coeff_X_mul]
    push_cast
    rw [mul_zero, zero_mul, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ]
    ring
  · rw [Finset.sum_range_succ, coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < N + 1)]
    push_cast
    rw [mul_zero, zero_mul, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show N + 1 - i = N - i + 1 by omega, pow_succ]
    ring

theorem w007486 {ι : Type} [DecidableEq ι] (a c : ι → 𝓞 L) (s : Finset ι) (R : (𝓞 L)[X]) (n : ℕ)
    (hR : R.natDegree ≤ n) (p : L × L) :
    w009707 ((∏ w ∈ s, (C (a w) * X + C (c w))) * R) (s.card + n) p =
      (∏ w ∈ s, ((a w : L) * p.1 + (c w : L) * p.2)) * w009707 R n p := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert w s hw ih =>
    have w795580 : ((∏ w ∈ s, (C (a w) * X + C (c w))) * R).natDegree ≤ s.card + n := by
      refine natDegree_mul_le.trans (add_le_add ?_ hR)
      have h0 := Polynomial.natDegree_prod_le (s := s) (f := fun w => C (a w) * X + C (c w))
      refine h0.trans ?_
      have h1 : ∀ w ∈ s, (C (a w) * X + C (c w)).natDegree ≤ 1 := fun w _ => natDegree_linear_le
      simpa using Finset.sum_le_sum h1
    rw [Finset.prod_insert hw, Finset.prod_insert hw, Finset.card_insert_of_notMem hw, mul_assoc,
      show s.card + 1 + n = (s.card + n) + 1 by omega, w997453 _ _ _ _ w795580, ih, mul_assoc]

theorem w055864 (m N : ℕ) (hm : m ≤ N) (p : L × L) :
    w009707 (X ^ m : (𝓞 L)[X]) N p = p.1 ^ m * p.2 ^ (N - m) := by
  unfold w009707
  rw [Finset.sum_eq_single m]
  · rw [coeff_X_pow_self]; push_cast; ring
  · intro i _ hi
    rw [coeff_X_pow, if_neg hi]; push_cast; ring
  · intro hm'
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hm)) hm'

end w920300.v493898.w704916.w760403
