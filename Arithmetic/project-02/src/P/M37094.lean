import P.M16209

namespace w439130.w902588.v581810

open Module
open scoped Classical

theorem w991725 : w697641 := by
  intro k _ d r g hg
  have pr : ∀ (s : Finset (Fin r)) (f : Fin r → k), d (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * d (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.erase_insert ha, d.leibniz, ih, add_comm, smul_eq_mul,
        smul_eq_mul, Finset.mul_sum]
      refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
      rw [Finset.erase_insert_of_ne fun e : a = i => ha (e ▸ hi), Finset.prod_insert (by simp [ha]), mul_assoc]
  have e : d g.det = ∑ i, (g.updateCol i fun j => d (g j i)).det := by
    simp only [Matrix.det_apply', map_sum, Derivation.leibniz, Derivation.map_intCast, mul_zero, add_zero, smul_eq_mul,
      pr, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Matrix.updateCol_self]
    congr 2
    exact Finset.prod_congr rfl fun j hj => (Matrix.updateCol_ne (Finset.ne_of_mem_erase hj)).symm
  rw [e, Matrix.trace_mul_comm, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    div_eq_inv_mul]
  simp only [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  rfl

end w439130.w902588.v581810
