module
public import P.M15964

public section

namespace w439130.w611278.v100749

open w768258

theorem w320795 : w111489 := by
  intro ι B _ _ C j
  refine ⟨fun c => ?_, fun c => ?_, fun c c' => ?_⟩
  · funext J
    simp only [w617093, w103277, Matrix.mulVec_sum, Matrix.mulVec_smul]
  · funext J
    rw [w617093, w617093, Matrix.mulVec_mulVec, ← Matrix.map_mul, C.diff_mul_diff,
      Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec]
    rfl
  · funext J
    simp only [w617093, Pi.add_apply, Matrix.mulVec_add]

end w439130.w611278.v100749
