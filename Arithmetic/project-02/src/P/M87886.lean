module
public import P.M69270

@[expose] public section

noncomputable section
namespace w387988.w607049
open NumberField Height Module MvPolynomial

theorem w226801 : w300647 := by
  intro K _ _ n j D a hcomm hsymm v u w573381 hu t q
  have w675665 : ∀ m k, ∑ l, v l * D k (D l (a t m)) = -∑ l, D k (v l) * D l (a t m) := by
    intro m k
    have h := congrArg (D k) (w573381 t m)
    rw [map_sum, map_zero] at h
    rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib, ← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have hT : ∑ p, u p * ∑ l, v l * D l (D p (a t q)) = 0 := by
    have e : ∀ p l, D l (D p (a t q)) = D q (D l (a t p)) := fun p l => by
      rw [hsymm t p q, hcomm]
    simp_rw [e, w675665, mul_neg, Finset.mul_sum]
    rw [Finset.sum_neg_distrib, Finset.sum_comm, neg_eq_zero]
    refine Finset.sum_eq_zero fun l _ => ?_
    have h2 : ∑ p, u p * (D q (v l) * D l (a t p)) = D q (v l) * ∑ p, u p * D p (a t l) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hsymm t l p]
      ring
    rw [h2, hu t l, mul_zero]
  have hW : ∑ l, v l * D l (∑ p, u p * D p (a t q)) =
      ∑ p, (∑ l, v l * D l (u p)) * D p (a t q) + ∑ p, u p * ∑ l, v l * D l (D p (a t q)) := by
    calc ∑ l, v l * D l (∑ p, u p * D p (a t q))
        = ∑ l, ∑ p, (v l * D l (u p) * D p (a t q) + u p * (v l * D l (D p (a t q)))) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          ring
      _ = _ := by
          rw [Finset.sum_comm]
          simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [hu t q, hT, add_zero] at hW
  simpa using hW.symm

end w387988.w607049
