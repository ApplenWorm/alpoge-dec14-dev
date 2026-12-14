import P.M87425

noncomputable section

namespace w439130.w618655.w127918

open MvPolynomial
open scoped Classical

variable {σ τ : Type}

def v725453 (p : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ p.support, (p.coeff m).natAbs

theorem w763100 (p : MvPolynomial σ ℤ) : w467944 p = p.totalDegree + v725453 p := rfl

theorem w765717 (p : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)} (h : p.support ⊆ S) :
    v725453 p = ∑ m ∈ S, (p.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by rw [notMem_support_iff.1 hm]; rfl

theorem w969921 (p q : MvPolynomial σ ℤ) : v725453 (p + q) ≤ v725453 p + v725453 q := by
  rw [w765717 (p + q) support_add, w765717 p (S := p.support ∪ q.support) Finset.subset_union_left,
    w765717 q (S := p.support ∪ q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (p.coeff m) (q.coeff m)

theorem w933109 (p : MvPolynomial σ ℤ) : v725453 (-p) = v725453 p := by
  rw [w765717 (-p) (S := p.support) (by rw [support_neg])]
  exact Finset.sum_congr rfl fun m _ => by rw [coeff_neg, Int.natAbs_neg]

theorem w297474 (p q : MvPolynomial σ ℤ) : v725453 (p - q) ≤ v725453 p + v725453 q := by
  rw [sub_eq_add_neg, ← w933109 q]
  exact w969921 _ _

theorem w092571 (m : σ →₀ ℕ) (a : ℤ) : v725453 (monomial m a) = a.natAbs := by
  rw [w765717 _ support_monomial_subset, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

theorem w810879 {κ : Type} (S : Finset κ) (f : κ → MvPolynomial σ ℤ) : v725453 (∑ i ∈ S, f i) ≤ ∑ i ∈ S, v725453 (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [v725453]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w969921 _ _).trans (Nat.add_le_add_left ih _)

theorem w355665 (i : σ) : v725453 (X i : MvPolynomial σ ℤ) = 1 := w092571 _ _

theorem w389428 (i j : σ) : v725453 (X i * X j : MvPolynomial σ ℤ) = 1 := by
  rw [X, X, monomial_mul_monomial, w092571]
  rfl

theorem w015310 (f : σ → τ) (p : MvPolynomial σ ℤ) : v725453 (rename f p) ≤ v725453 p := by
  conv_lhs => rw [p.as_sum, map_sum]
  exact (w810879 _ _).trans (Finset.sum_le_sum fun m _ => by rw [rename_monomial, w092571])

theorem w611136 (f : σ → τ) (p : MvPolynomial σ ℤ) : w467944 (rename f p) ≤ w467944 p :=
  Nat.add_le_add (totalDegree_rename_le f p) (w015310 f p)

theorem w277377 (i : σ) (p : MvPolynomial σ ℤ) : v725453 (pderiv i p) ≤ v725453 p * p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (w810879 _ _).trans ?_
  rw [v725453, Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [pderiv_monomial, w092571, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ ((Finsupp.le_degree i m).trans (le_totalDegree hm))

theorem w951840 (p q : MvPolynomial σ ℤ) : w467944 (p - q) ≤ w467944 p + w467944 q := by
  have h1 := totalDegree_sub p q
  have h2 := w297474 p q
  rw [w763100, w763100, w763100]
  omega

theorem w483839 (i : σ) : w467944 (X i : MvPolynomial σ ℤ) = 2 := by rw [w763100, totalDegree_X, w355665]

theorem w206661 (i j : σ) : w467944 (X i * X j : MvPolynomial σ ℤ) ≤ 3 := by
  have h := totalDegree_mul (X i : MvPolynomial σ ℤ) (X j)
  rw [totalDegree_X, totalDegree_X] at h
  rw [w763100, w389428]
  omega

end w439130.w618655.w127918
