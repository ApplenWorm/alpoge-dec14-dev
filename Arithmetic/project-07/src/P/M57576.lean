module
public import P.M88359

@[expose] public section

namespace w387988.w897473
open w439130.V.w618655

theorem w601084 : w960686 := by
  intro w092569 hWr w006974 w384468 w823719 w600142 w236687 w729143 w690977 w497603 w951566 G G' w922230 w188411
  have hG : w767388 G := w922230.1
  have w626430 : w767388 G^[3] := (w690977 G hG).2.1 2
  have hMod := w600142 w690977 (w006974 w092569 hWr) w384468 G^[3] w626430 (w823719 w690977 G hG)
  rw [← Function.iterate_mul] at hMod
  exact w729143 w690977 w497603 w951566 G G' w922230 w188411 hMod (w236687 w690977 w497603 G hG)

end w387988.w897473
