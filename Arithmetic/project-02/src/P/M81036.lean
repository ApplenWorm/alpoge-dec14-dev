import P.M66533
import P.M95348
import P.M09580
import P.M50354
import P.M72276
import P.M93757
import P.M33104
import P.M54124
import P.M47561
import P.M08953
import P.M07434
import P.M36876

namespace w439130.w705092.w494574
open w541206.w676963 w541206.v476208

theorem w867050 (r : w283650) (w454279 : w209264.w836271) (w719260 : w953830 → w752969)
    (size : w953830 → v755423) : w520644 := by
  obtain ⟨point, -, w814347, -, w960936, w799212, height, weights, last, -⟩ := r
  exact w524547 w960936 w799212 Cone.w571735 (w454279.top ⟨(w057328.v357201 w727006).w754461, v205952, point, w814347,
    w907240, w468690, w777392 w468690, w839229, w625728 v205952,
    w162845 v205952 (w508063 w823593.w652370.w130481 w823593.w531746 w468690)⟩) (w719260 point)
    (size point) weights Cone.w994371 height last

end w439130.w705092.w494574
