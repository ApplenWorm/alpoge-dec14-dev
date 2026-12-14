import P.M31453

noncomputable section
namespace w439130.v240138.w926867
open Polynomial Module Matrix Algebra

variable {K L : Type} [Field K] [Field L] [Algebra K L] [CharZero K]

theorem w375386 {F : IntermediateField K L} [FiniteDimensional F L] (B : PowerBasis F L)
    (S : Subring L)
    (hM : ∀ i j : Fin B.dim, ((trace F L (B.gen ^ (i : ℕ) * B.gen ^ (j : ℕ)) : F) : L) ∈ S)
    {y : L} (hy : ∀ i : Fin B.dim, ((trace F L (y * B.gen ^ (i : ℕ)) : F) : L) ∈ S) :
    ((discr F B.basis : F) : L) * y ∈ Subring.closure (S ∪ {B.gen} : Set L) := by
  classical
  let T : Subring F := S.comap (algebraMap F L)
  have hinv : IsUnit (traceMatrix F B.basis).det := by
    simpa [← discr_def] using discr_isUnit_of_basis _ B.basis
  have H : (traceMatrix F B.basis).det • (traceMatrix F B.basis) *ᵥ (B.basis.equivFun y) =
      (traceMatrix F B.basis).det • fun i => trace F L (y * B.basis i) := by
    congr; exact traceMatrix_of_basis_mulVec _ _
  have key : ∀ i, ((traceMatrix F B.basis).det • B.basis.equivFun y) i ∈ T := by
    intro i
    have cramer := mulVec_cramer (traceMatrix F B.basis) fun i => trace F L (y * B.basis i)
    rw [← H, ← mulVec_smul] at cramer
    replace cramer := congr_arg (mulVec (traceMatrix F B.basis)⁻¹) cramer
    rw [mulVec_mulVec, nonsing_inv_mul _ hinv, mulVec_mulVec, nonsing_inv_mul _ hinv, one_mulVec,
      one_mulVec] at cramer
    rw [← congr_fun cramer i, cramer_apply, det_apply]
    refine T.sum_mem fun σ _ => ?_
    rw [Units.smul_def]
    refine T.zsmul_mem (T.prod_mem fun j _ => ?_) _
    by_cases hji : j = i
    · simp only [updateCol_apply, hji, PowerBasis.coe_basis, ite_true]
      exact hy _
    · simp only [updateCol_apply, hji, ite_false, traceMatrix_apply, traceForm_apply,
        PowerBasis.coe_basis]
      exact hM _ _
  rw [← B.basis.sum_repr y, Finset.mul_sum]
  refine Subring.sum_mem _ fun i _ => ?_
  have hi := key i
  rw [Pi.smul_apply, smul_eq_mul, Basis.equivFun_apply, ← discr_def] at hi
  rw [Algebra.smul_def, ← mul_assoc, PowerBasis.coe_basis]
  refine Subring.mul_mem _ (Subring.subset_closure (.inl ?_)) (Subring.pow_mem _ (Subring.subset_closure (.inr rfl)) _)
  simpa [T, Subring.mem_comap, IntermediateField.algebraMap_apply] using hi

theorem w031763 {F : IntermediateField K L} [FiniteDimensional F L] (B : PowerBasis F L)
    (i : Fin B.dim) : trace F L ((aeval B.gen (derivative (minpoly F B.gen)))⁻¹ * B.gen ^ (i : ℕ)) =
      if (i : ℕ) = B.dim - 1 then 1 else 0 := by
  classical
  have hd : 0 < B.dim := B.dim_pos
  let i0 : Fin B.dim := ⟨B.dim - 1, by omega⟩
  have e := (Basis.traceDual_eq_iff (b := B.basis) (v := B.basis.traceDual)).1 rfl i0 i
  have hc : (minpolyDiv F B.gen).coeff (B.dim - 1) = 1 := by
    have h1 := natDegree_minpolyDiv_succ (Algebra.IsIntegral.isIntegral (R := F) B.gen)
    rw [B.natDegree_minpoly] at h1
    have := (minpolyDiv_monic (Algebra.IsIntegral.isIntegral (R := F) B.gen)).leadingCoeff
    rw [Polynomial.leadingCoeff, show (minpolyDiv F B.gen).natDegree = B.dim - 1 by omega] at this
    exact this
  rw [Basis.traceDual_powerBasis_eq, hc, one_div] at e
  simpa [traceForm_apply, PowerBasis.coe_basis, i0, Fin.ext_iff, eq_comm] using e

end w439130.v240138.w926867
