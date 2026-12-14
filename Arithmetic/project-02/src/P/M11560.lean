import P.M69025

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

theorem w303047 {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ[X]) (hM : M.det ≠ 0) :
    Module.rank ℂ ((Fin k → ℂ[X]) ⧸ LinearMap.range M.vecMulLinear) = M.det.natDegree := by
  have hinj : Function.Injective M.vecMulLinear :=
    (injective_iff_map_eq_zero _).2 fun v w573381 => Matrix.eq_zero_of_vecMul_eq_zero hM w573381
  set N := LinearMap.range M.vecMulLinear
  let e : (Fin k → ℂ[X]) ≃ₗ[ℂ[X]] N := LinearEquiv.ofInjective _ hinj
  have h : Module.finrank ℂ[X] N = Module.finrank ℂ[X] (Fin k → ℂ[X]) := e.symm.finrank_eq
  let b := Pi.basisFun ℂ[X] (Fin k)
  let a := Submodule.smithNormalFormCoeffs b h
  let b' := Submodule.smithNormalFormTopBasis b h
  have ha : ∀ i, a i ≠ 0 := Submodule.smithNormalFormCoeffs_ne_zero b h
  let e' := b'.equiv (Submodule.smithNormalFormBotBasis b h) (Equiv.refl _)
  have hdiag : N.subtype ∘ₗ (e' : (Fin k → ℂ[X]) →ₗ[ℂ[X]] N) = Matrix.toLin b' b' (Matrix.diagonal a) :=
    b'.ext fun i => by
      rw [Matrix.toLin_self, Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.diagonal_apply_ne _ hj, zero_smul])
        (by simp), Matrix.diagonal_apply_eq]
      exact (congrArg Subtype.val (b'.equiv_apply i _ (Equiv.refl _))).trans
        (Submodule.smithNormalFormBotBasis_def b h i)
  have w557112 : Associated M.det (∏ i, a i) := by
    have h₁ : N.subtype ∘ₗ (e : (Fin k → ℂ[X]) →ₗ[ℂ[X]] N) = Matrix.toLin' M.transpose := by
      rw [Matrix.toLin'_apply', Matrix.mulVecLin_transpose]
      rfl
    have h₂ := LinearMap.associated_det_comp_equiv N.subtype e e'
    rwa [h₁, hdiag, LinearMap.det_toLin', LinearMap.det_toLin, Matrix.det_transpose, Matrix.det_diagonal] at h₂
  have hfin : ∀ i, Module.Finite ℂ (ℂ[X] ⧸ Ideal.span {a i}) := fun i => (AdjoinRoot.powerBasis (ha i)).finite
  have : Module.Finite ℂ ((Fin k → ℂ[X]) ⧸ N) :=
    Module.Finite.equiv ((N.quotientEquivPiSpan b h).restrictScalars ℂ).symm
  rw [← Module.finrank_eq_rank, Submodule.finrank_quotient_eq_sum ℂ b h,
    natDegree_eq_of_degree_eq (degree_eq_degree_of_associated w557112), natDegree_prod _ _ fun i _ => ha i]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => finrank_quotient_span_eq_natDegree)

end w439130.w705092.w742786
