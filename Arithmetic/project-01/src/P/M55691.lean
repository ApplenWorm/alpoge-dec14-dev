import P.M32657
import P.M99945
import P.M48928
set_option autoImplicit false

namespace w803620.w719281
open w740347.w196953.J

theorem v343061 (w641148 : w803620.w710439) : w803620.w275580 := by
  intro K L _ _ _ _ t tr top gt
  obtain ⟨D, du⟩ := w979282 (w131110 tr top)
  obtain ⟨m, m0, g, w586492, h⟩ := (w641148 K L gt.1 Unit _ D ⟨gt.1, w131110 tr top, du⟩ Unit fun _ => t).1 gt
  refine w117377 tr top (D ()) ((du () ()).trans (if_pos rfl)) m0 w586492 fun O w269440 o => ?_
  obtain ⟨u, hu, b⟩ := h O ⟨w269440, o⟩
  refine ⟨u (), hu (), b.trans ?_⟩
  rw [w707046, Matrix.det_unique]
  exact mul_le_of_le_one_left' (inv_le_one_of_one_le₀ (le_max_left _ _))

end w803620.w719281
