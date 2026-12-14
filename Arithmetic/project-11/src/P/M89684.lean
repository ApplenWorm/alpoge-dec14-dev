import P.M03596
import Mathlib.Algebra.MvPolynomial.PDeriv

section

noncomputable section
namespace w403962.w408800.w347984
open MvPolynomial

namespace w985045

variable {σ : Type}

theorem w567830 (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    w403962.w526300 P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold w403962.w526300
  refine Finset.sum_subset h fun a _ ha => ?_
  simp [notMem_support_iff.mp ha]

theorem w802252 : w403962.w526300 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [w403962.w526300]

theorem w187810 (P Q : MvPolynomial σ ℤ) : w403962.w526300 (P + Q) ≤ w403962.w526300 P + w403962.w526300 Q :=
    by
  classical
  rw [w567830 (P + Q) (P.support ∪ Q.support) support_add,
    w567830 P (P.support ∪ Q.support) Finset.subset_union_left,
    w567830 Q (P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem w856059 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w403962.w526300 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w403962.w526300 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w802252]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w187810 _ _).trans (Nat.add_le_add_left ih _)

theorem w289370 (m : σ →₀ ℕ) (c : ℤ) : w403962.w526300 (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, w802252]
  · simp [w403962.w526300, support_monomial, hc]

theorem w748342 (P Q : MvPolynomial σ ℤ) : w403962.w526300 (P * Q) ≤ w403962.w526300 P * w403962.w526300 Q :=
    by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (w856059 _ _).trans ?_
  unfold w403962.w526300
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (w856059 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, w289370, Int.natAbs_mul]

theorem w775602 : w403962.w526300 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', w289370]
  rfl

theorem w192587 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w403962.w526300 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, w403962.w526300 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w775602]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (w748342 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem w473754 (P : MvPolynomial σ ℤ) (n : ℕ) : w403962.w526300 (P ^ n) ≤ w403962.w526300 P ^ n := by
  simpa using w192587 (Finset.range n) fun _ => P

theorem w663916 (P : MvPolynomial σ ℤ) {a : σ →₀ ℕ} (ha : a ∈ P.support) (i : σ) :
    a i ≤ P.totalDegree := by
  classical
  refine le_trans ?_ (le_totalDegree ha)
  by_cases hi : i ∈ a.support
  · exact Finset.single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) hi
  · simp [Finsupp.notMem_support_iff.mp hi]

theorem w585398 (P : MvPolynomial σ ℤ) (i : σ) : (pderiv i P).totalDegree ≤
    P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  set e : σ →₀ ℕ := a - Finsupp.single i 1 with he
  change ∑ j ∈ e.support, e j ≤ ∑ j ∈ a.support, a j
  calc ∑ j ∈ e.support, e j
      ≤ ∑ j ∈ e.support, a j :=
        Finset.sum_le_sum fun j _ => by rw [he, Finsupp.tsub_apply]; exact Nat.sub_le _ _
    _ ≤ ∑ j ∈ a.support, a j := Finset.sum_le_sum_of_subset Finsupp.support_tsub

theorem w312832 (P : MvPolynomial σ ℤ) (i : σ) :
    w403962.w526300 (pderiv i P) ≤ P.totalDegree * w403962.w526300 P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (w856059 _ _).trans ?_
  change _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [pderiv_monomial, w289370, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ (w663916 P ha i)

variable {τ : Type}

end w985045

end w403962.w408800.w347984
