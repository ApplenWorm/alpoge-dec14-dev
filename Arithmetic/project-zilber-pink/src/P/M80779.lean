import P.M77963
import P.M93026

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.w276988
open w581521 w581521.w063846 K K.P
open w964983 (w379299 v376252)

theorem w388663 {F : ℕ → ℕ} (g : w265480 F) : w775187 (w733626 F) := by
  intro D R b h l
  have := w126738.w601798 v783589.w175094 g h.1
  have : w387423 (w601798 g h.1) D 0 := ⟨h⟩
  have k : (w601798 g h.1).v836415 95 ≤ b := w298627 g l
  refine ⟨w377051 (w402775 (w601798 g h.1) 95) k, w377051 (w402775 (w601798 g h.1) 95) k, w377051 (w402775 (w601798 g h.1) 95) k,
    w377051 (w402775 (w601798 g h.1) 95) k, w377051 (w402775 (w601798 g h.1) 95) k, w377051 (w402775 (w601798 g h.1) 95) k, w377051 (w402775 (w601798 g h.1) 95) k⟩

end w399838.w276988
