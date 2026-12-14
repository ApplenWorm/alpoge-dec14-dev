module

public import P.M61903

@[expose] public section

namespace w387988

private lemma w336521 (A B u : ℤ) :
    w160820 (u ^ 4 * A) (u ^ 6 * B) = u ^ 12 * w160820 A B := by
  unfold w160820
  ring

theorem w296481 : w760700 := by
  intro N w335322 w388331 w690977 A B hD P hP
  obtain ⟨A', B', u, hu, w618660, rfl, rfl⟩ := w388331 A B hD
  have hD' : w160820 A' B' ≠ 0 := by
    intro h
    apply hD
    rw [w336521, h, mul_zero]
  obtain ⟨e⟩ := w335322 A' B' u hu hD'
  have w230038 : addOrderOf (e.symm P) = addOrderOf P :=
    addOrderOf_injective e.symm.toAddMonoidHom e.symm.injective P
  have w674138 : IsOfFinAddOrder (e.symm P) := by
    rw [← addOrderOf_pos_iff, w230038]
    exact addOrderOf_pos_iff.mpr hP
  rw [← w230038]
  exact w690977 A' B' hD' w618660 (e.symm P) w674138

end w387988
