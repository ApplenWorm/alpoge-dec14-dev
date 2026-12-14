module
public import P.M39432

@[expose] public section

noncomputable section

namespace w439130.v861911.w418408

open MvPolynomial

private lemma w500559 {K : Type} [Field K] {g : MvPolynomial (Fin 0) K}
    (hg : g.IsHomogeneous 1) : g = 0 := by
  by_contra w713276
  have h := hg.totalDegree w713276
  rw [eq_C_of_isEmpty g, totalDegree_C] at h
  exact absurd h (by decide)

theorem w778004 : w282457 := by
  intro m ι K _ _ _ f _ _ g hg
  rw [w500559 hg]
  exact Ideal.zero_mem _

end w439130.v861911.w418408
