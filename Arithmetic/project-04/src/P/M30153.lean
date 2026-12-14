import P.M33989
import P.M63047

set_option autoImplicit false
noncomputable section
namespace w258468.w293786.W
open w258468.W

theorem w147498 (w225801 : w258468.W.w583614) : w258468.W.w108480 := by
  unfold w258468.W.w108480 w258468.W.w850611
  refine ⟨fun s => w199358 6 (5 * s + 1) s, fun s => ?_, fun s n => ?_⟩
  · have hb : w488775 7 1 s (5 * s + 1) := w488775.v728589 (by have := w027287 (k := 7) (j := 0) (x := s); nlinarith [Nat.mul_le_mul this this, Nat.le_mul_self s]) (by norm_num)
    exact (w488775.v480059 (k := 6) le_rfl (w488775.v570375 (a := s)) hb).mono (by norm_num)
  · by_cases e : n ≤ s
    · exact w619839 (w403376 w225801 n s) (w235323 le_rfl (by omega) le_rfl)
    · exact w085911 (by omega)

end w258468.w293786.W
