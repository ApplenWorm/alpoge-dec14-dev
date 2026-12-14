module
public import P.M94832
public import P.M55162

@[expose] public section

namespace w439130.v262029.v131027

open w387988 IsDedekindDomain NumberField Real

theorem w628654 : w760770 := by
  intro F _ _ x p hp w157548
  refine w763341.w713944 x hp.one_lt.le fun w hw hwp => w157548 w hwp ?_
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hw
  have h := (w439130.w203918.w672126 F w x hx).1
  by_contra hneg
  exact (not_le.mpr hw) (h.mpr (not_lt.mp hneg))

end w439130.v262029.v131027
