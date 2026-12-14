import P.M51804

namespace w439130.v262029.w451509.w139836.w042895
open w439130.w000119

namespace w391830

private theorem w065116 (F : Type) [Field F] [NumberField F] (x : NumberField.RingOfIntegers F) (B : ℝ)
    (hB : w439130.v896959.w168457 x ≤ B) : 0 ≤ w439130.v896959.w627752 F + B := by
  have h1 := w439130.v896959.w421693 F
  have h2 : 0 ≤ w439130.v896959.w168457 x := by
    unfold w439130.v896959.w168457
    exact Real.log_nonneg (le_max_left _ _)
  linarith

end w391830

theorem w771654 : w391830 := by
  intro d q δ A A' hA hF F _ _ hd G hG hsq B hB a b hb h0 hh
  apply hF F hd G hG hsq B hB a b hb h0
  exact le_trans (mul_le_mul_of_nonneg_right hA (w391830.w065116 F (G.coeff 0) B (hB 0))) hh

end w439130.v262029.w451509.w139836.w042895
