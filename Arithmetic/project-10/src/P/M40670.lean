module
public import P.M83014

public section

namespace w387988

private lemma w839310 (A B u : ℤ) :
    w160820 (u ^ 4 * A) (u ^ 6 * B) = u ^ 12 * w160820 A B := by
  unfold w160820
  ring

theorem w663920 : w671159 := by
  intro w335322 w388331 w690977
  obtain ⟨N, hN⟩ := w690977
  refine ⟨N, fun A B hD P hP => ?_⟩
  obtain ⟨A', B', u, hu, w618660, rfl, rfl⟩ := w388331 A B hD
  have hD' : w160820 A' B' ≠ 0 := by
    intro h
    apply hD
    rw [w839310, h, mul_zero]
  obtain ⟨e⟩ := w335322 A' B' u hu hD'
  have w230038 := e.symm.addOrderOf_eq P
  rw [← w230038]
  exact hN A' B' hD' w618660 _ (addOrderOf_pos_iff.mp (w230038 ▸ hP.addOrderOf_pos))

end w387988
