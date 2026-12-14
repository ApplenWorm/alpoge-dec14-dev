module
public import P.M12160

@[expose] public section

namespace w439130.v262029.w374723.v074912
open MvPolynomial w439130.V.w618655 w439130.V.w618655.v074912

private theorem w732418 {ι F : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid F] (T : Finset ι)
    (f : ι → F) (hf : ∀ l ∈ T, f l = 0) : ∑ l, f l = ∑ j : {i // i ∉ T}, f j := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) f]
  simp [hf]

theorem w692937 : w945950 := by
  intro ι F _ _ _ T ρ x hx w557112
  set M := (w981541 T ρ).map (aeval x) with hM
  have hMdet : M.det = 0 := by
    rw [← w557112, hM]
    exact (AlgHom.map_det (aeval x) _).symm
  obtain ⟨v, w961853, w573381⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  let w : ι → F := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hw : w = 0 := by
    refine hx.2 w (fun l hl => by simp [w, hl]) fun i hi => ?_
    rw [w732418 T _ fun l hl => by simp [w, hl]]
    have w731994 := congrFun w573381 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.map_apply, w981541, Matrix.of_apply,
      Pi.zero_apply] at w731994
    rw [← w731994]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [w, j.2, mul_comm]
  refine w961853 (funext fun j => ?_)
  have := congrFun hw j
  simpa [w, j.2] using this

end w439130.v262029.w374723.v074912
