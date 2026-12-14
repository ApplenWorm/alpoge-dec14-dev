import Mathlib
set_option autoImplicit false
namespace w249175.P.w231060
open MvPolynomial DirectSum Finset
attribute [local instance] MvPolynomial.gradedAlgebra
variable {ι k : Type} [Field k]
theorem w857491 {S : Set (MvPolynomial ι k)} (h : ∀ P ∈ S, ∃ e, P.IsHomogeneous e) {i : ι} {a : MvPolynomial ι k} {c : ℕ} (d : a.totalDegree ≤ c) (m : 1 - a * (X i - 1) ∈ Ideal.span S) :
    X i ^ (c + 1) ∈ Ideal.span S := by
  have hI := Ideal.homogeneous_span (homogeneousSubmodule ι k) S h
  have x : (X i : MvPolynomial ι k) ∈ homogeneousSubmodule ι k 1 := isHomogeneous_X k i
  have o : (1 : MvPolynomial ι k) ∈ homogeneousSubmodule ι k 0 := isHomogeneous_one ι k
  have e := fun n => hI n m
  simp only [mul_sub, mul_one, decompose_sub, DirectSum.sub_apply, AddSubgroupClass.coe_sub] at e
  have s : ∀ n, X i ^ n + (decompose (homogeneousSubmodule ι k) a n : MvPolynomial ι k) ∈ Ideal.span S := fun n => by
    induction n with
    | zero =>
      have := e 0
      rwa [decompose_of_mem_same _ o, coe_decompose_mul_of_right_mem_of_not_le _ x (by omega), zero_sub, sub_neg_eq_add, ← pow_zero (X i)] at this
    | succ n ih =>
      have := e (n + 1)
      rw [decompose_of_mem_ne _ o n.succ_ne_zero.symm, coe_decompose_mul_add_of_right_mem _ x] at this
      convert add_mem this (Ideal.mul_mem_right (X i) _ ih) using 1
      ring
  have := s (c + 1)
  rwa [show (decompose (homogeneousSubmodule ι k) a (c + 1) : MvPolynomial ι k) = 0 from
    (decomposition.decompose'_apply a _).trans (homogeneousComponent_eq_zero _ _ (Nat.lt_succ_of_le d)), add_zero] at this
theorem all [Fintype ι] {I : Ideal (MvPolynomial ι k)} {c : ℕ} (h : ∀ i, X i ^ (c + 1) ∈ I) (P : MvPolynomial ι k) (p : P.IsHomogeneous (Fintype.card ι * c + 1)) : P ∈ I := by
  rw [P.as_sum]
  refine I.sum_mem fun d m => ?_
  have e := (Finsupp.degree_eq_sum d).symm.trans (by_contra fun z => mem_support_iff.1 m (p.coeff_eq_zero z))
  obtain ⟨i, -, l⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => c) (g := d) (by rw [e, sum_const, card_univ, smul_eq_mul]; omega)
  refine I.mem_of_dvd ?_ (h i)
  rw [X_pow_eq_monomial]
  exact monomial_dvd_monomial.2 ⟨.inr (Finsupp.single_le_iff.2 l), one_dvd _⟩
theorem v952775 {n R x : ℕ} (h : n ≤ R) (l : R + 5 ≤ x) : n * ((n + 2) * (R + 1 + 1) ^ (n + 2)) + 1 ≤ (x ^ x ^ x ^ x ^ x).factorial := by
  have x1 : 1 < x := by omega
  refine le_trans (Nat.succ_le_of_lt ?_) (Nat.self_le_factorial _)
  calc _ ≤ x * (x * x ^ (n + 2)) := by gcongr <;> omega
    _ = x ^ (n + 4) := by ring
    _ < x ^ x := Nat.pow_lt_pow_right x1 (by omega)
    _ ≤ _ := Nat.pow_le_pow_right x1.le (Nat.le_self_pow (by positivity) x)
end w249175.P.w231060
