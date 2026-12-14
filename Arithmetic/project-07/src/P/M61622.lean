module
public import P.M48761

@[expose] public section

noncomputable section
namespace w439130.v262029.w374723.w838338
open MvPolynomial w439130.V w439130.V.w618655

theorem w487551 : w110511 := by
  intro ι R F _ _ _ _ _ T ρ x hx w557112
  classical
  set M : Matrix {l // l ∉ T} {l // l ∉ T} F := fun i j => aeval x (pderiv (j : ι) (ρ i))
  have hM : M.det = 0 :=
    (AlgHom.map_det (aeval x) (Matrix.of fun i j : {l // l ∉ T} => pderiv (j : ι) (ρ i))).symm.trans w557112
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hM
  set v : ι → F := fun l => if h : l ∈ T then 0 else w ⟨l, h⟩
  have w573381 : v = 0 := by
    refine hx.2 v (fun l hl => by simp [v, hl]) (fun i hi => ?_)
    have w908846 := congrFun hw ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M] at w908846
    rw [← w908846]
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    simp [v, mul_comm]
    exact Finset.sum_congr rfl fun l _ => by simp [l.2]
  apply hw0
  funext j
  have hj := congrFun w573381 j
  simpa [v, j.2] using hj

end w439130.v262029.w374723.w838338
