module
public import P.M64109

@[expose] public section

namespace w439130.w611278.v160468

open MvPolynomial

private noncomputable def w507041 {k G σ : Type*} [CommRing k] [CommRing G] [Algebra k G]
    (f : G →ₗ[k] k) (R : MvPolynomial σ G) : MvPolynomial σ k :=
  ∑ m ∈ R.support, monomial m (f (R.coeff m))

private lemma w421275 {k G σ : Type*} [CommRing k] [CommRing G] [Algebra k G]
    (f : G →ₗ[k] k) (R : MvPolynomial σ G) (m : σ →₀ ℕ) :
    (w507041 f R).coeff m = f (R.coeff m) := by
  classical
  rw [w507041, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.mp h, map_zero]

private lemma w166205 {k G σ : Type*} [CommRing k] [CommRing G] [Algebra k G]
    (f : G →ₗ[k] k) (R : MvPolynomial σ G) (t : σ → k) :
    eval t (w507041 f R) = f (eval (fun i => algebraMap k G (t i)) R) := by
  rw [w507041, map_sum, eval_eq, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp_rw [eval_monomial, Finsupp.prod, ← map_pow, ← map_prod, ← Algebra.commutes,
    ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem w644768 : w261628 := by
  intro k G σ _ _ _ _ P Q h
  rw [← sub_eq_zero]
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  refine (Module.forall_dual_apply_eq_zero_iff k _).mp fun f => ?_
  have hf : w507041 f (P - Q) = 0 := MvPolynomial.funext fun t => by
    rw [w166205, map_sub, h t, sub_self, map_zero, map_zero]
  simpa [w421275] using congrArg (fun R => R.coeff m) hf

end w439130.w611278.v160468
