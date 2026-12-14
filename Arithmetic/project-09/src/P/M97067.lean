import P.M06603

namespace w439130.v861911
open MvPolynomial Matrix

theorem w130639 : w866641 := by
  intro τ F _ _ _ β x n S
  classical
  let J : Matrix S.D S.D F := Matrix.of fun i j => aeval x (pderiv j.1 (S.R i.1))
  have w513829 : IsUnit J.det := isUnit_iff_ne_zero.mpr S.jacobian
  let u : τ → S.D → F := fun s => J⁻¹ *ᵥ fun i => -aeval x (pderiv s (S.R i.1))
  refine ⟨fun s l => (if h : l ∈ S.D then u s ⟨l, h⟩ else 0) + if s = l then 1 else 0, ?_⟩
  intro s hs
  refine ⟨fun t ht => by simp [ht], fun i hi => ?_⟩
  have key : J *ᵥ u s = fun i => -aeval x (pderiv s (S.R i.1)) := by
    simp only [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ w513829, Matrix.one_mulVec]
  have hi' := congrFun key ⟨i, hi⟩
  simp only [Matrix.mulVec, dotProduct, J, Matrix.of_apply] at hi'
  have hsplit : ∑ l, (if h : l ∈ S.D then u s ⟨l, h⟩ else 0) * aeval x (pderiv l (S.R i)) =
      ∑ j : S.D, u s j * aeval x (pderiv j.1 (S.R i)) := by
    rw [← Finset.sum_subset (Finset.subset_univ S.D) fun l _ hl => by simp [hl], ← Finset.sum_attach S.D,
      Finset.univ_eq_attach]
    exact Finset.sum_congr rfl fun l _ => by simp [l.2]
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, hsplit]
  rw [Finset.sum_congr rfl fun j _ => mul_comm (u s j) _, hi', neg_add_cancel]

end w439130.v861911
