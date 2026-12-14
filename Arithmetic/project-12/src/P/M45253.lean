module
public import P.M63833

@[expose] public section

noncomputable section
namespace w439130.v262029.w374723.v074912
open MvPolynomial

theorem w425407 : w390203 := by
  intro ι _ _ T ρ
  refine ⟨fun k => ∑ l, (w981541 T ρ).adjugate l k • pderiv (l : ι), fun k j => ?_⟩
  have h := congrFun (congrFun (Matrix.mul_adjugate (w981541 T ρ)) j) k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
  change (∑ l, (w981541 T ρ).adjugate l k • pderiv (l : ι)) (ρ j) = _
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  by_cases hkj : k = j
  · subst hkj
    simpa [w981541, mul_comm] using h
  · simpa [w981541, mul_comm, hkj, Ne.symm hkj] using h

end w439130.v262029.w374723.v074912
