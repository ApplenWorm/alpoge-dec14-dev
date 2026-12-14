module
public import P.M36394

@[expose] public section

noncomputable section
namespace w439130.v262029.w487073.w836271
open NumberField

theorem w374547 : w086682 := by
  intro F _ _ d p _ σ x w728137 hx i
  have hN : ((Algebra.norm ℤ x : ℤ) : w357961.w080701.w702044 p) ≠ 0 := by
    rwa [Ne, CharP.intCast_eq_zero_iff (w357961.w080701.w702044 p) p]
  have hc : WittVector.constantCoeff (∏ j, σ j x) ≠ 0 := by
    rw [w728137 x, map_intCast]
    exact hN
  rw [map_prod, Finset.prod_ne_zero_iff] at hc
  simpa [WittVector.constantCoeff_apply] using hc i (Finset.mem_univ i)

end w439130.v262029.w487073.w836271
