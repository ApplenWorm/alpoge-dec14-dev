import P.M60708
import P.M11848

namespace w439130.E.v798222
open w439130 w439130.v896959

theorem w664973 : w393168 := by
  intro d ε A A' h hA F _ _ hF x h0 h1
  have h2 := hA F hF x h0 h1
  have h3 := w421693 F
  unfold w627752 at h3
  have h4 := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ 1 + Real.log |(NumberField.discr F : ℝ)|)
  linarith

end w439130.E.v798222
