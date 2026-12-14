import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat

section

namespace w403962
open MvPolynomial

variable {σ : Type}

def w526300 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem w652168 (m : σ →₀ ℕ) (c : ℤ) :
    (monomial m c).totalDegree ≤ m.sum fun _ e => e :=
  totalDegree_monomial_le m c

private theorem w567830 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : w526300 P = ∑ m ∈ S, (P.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by simp [notMem_support_iff.mp hm]

theorem w187810 (P Q : MvPolynomial σ ℤ) : w526300 (P + Q) ≤ w526300 P + w526300 Q := by
  classical
  rw [w567830 support_add, w567830 Finset.subset_union_left,
    w567830 Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

theorem w423254 (P : MvPolynomial σ ℤ) : w526300 (-P) = w526300 P := by
  simp [w526300]

theorem w289370 (m : σ →₀ ℕ) (c : ℤ) : w526300 (monomial m c) = c.natAbs := by
  classical
  rcases eq_or_ne c 0 with rfl | hc
  · simp [w526300]
  · simp [w526300, support_monomial, hc]

theorem w802252 : w526300 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [w526300]

theorem w775602 : w526300 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, w289370, Int.natAbs_one]

theorem w856059 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w526300 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, w526300 (f j) :=
  Finset.le_sum_of_subadditive w526300 w802252.le w187810 s f

theorem w748342 (P Q : MvPolynomial σ ℤ) : w526300 (P * Q) ≤ w526300 P * w526300 Q := by
  calc w526300 (P * Q)
      = w526300 (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := by
        conv_lhs => rw [P.as_sum, Q.as_sum]
        simp_rw [Finset.sum_mul_sum, monomial_mul_monomial]
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        (w856059 _ _).trans <| Finset.sum_le_sum fun a _ =>
          (w856059 _ _).trans_eq <| by simp_rw [w289370]
    _ = w526300 P * w526300 Q := by
        simp_rw [w526300, Finset.sum_mul_sum, Int.natAbs_mul]

theorem w473754 (P : MvPolynomial σ ℤ) (k : ℕ) : w526300 (P ^ k) ≤ w526300 P ^ k := by
  induction k with
  | zero => simp [w775602]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (w748342 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem w192587 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w526300 (∏ j ∈ s, f j) ≤ ∏ j ∈ s, w526300 (f j) :=
  Finset.le_prod_of_submultiplicative w526300 w775602.le w748342 s f

theorem w526343 {X : ℕ} (hX : 2 ≤ X) (b : ℕ) : b ≤ X ^ b :=
  (Nat.lt_pow_self hX).le

theorem w162380 (c : ℤ) : w526300 (C c : MvPolynomial σ ℤ) = c.natAbs := by
  rw [C_apply, w289370]

theorem w669383 (i : σ) : w526300 (X i : MvPolynomial σ ℤ) = 1 :=
  w289370 _ 1

end w403962
