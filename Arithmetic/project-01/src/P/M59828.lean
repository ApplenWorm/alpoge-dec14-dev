import P.M35633
import P.M61505

set_option autoImplicit false

namespace w616241
open w439130.v819083

theorem w738248 : w842224 fun g => 2 ^ 2 ^ 2 ^ (10 ^ 15 * ((g + 1) ^ 3 + 1) ^ 5) + 1 := by
  have three : ∀ x, w351061.w719260 3 x = 2 ^ 2 ^ 2 ^ x := fun _ => rfl
  have h := w947448 w439130.w906888.w487073.w638647 _ w293031
  simp only [three] at h
  exact h

theorem w671808 : w093412 := w826966 w738248

theorem w882015 : w878797 := w572944 w738248

theorem w389233 : w783654 := w026495 w738248

theorem w065637 : w919775 := w967712 w738248

end w616241
