import P.M47644
import P.M27203
import P.M22655
import P.M17721
import P.M97357
import P.M63289
import P.M43808

noncomputable section
namespace w439130.w906888.w042895
open MvPolynomial NumberField w439130.v896959 w439130.w000119

theorem w618993 : w272142 := by
  intro F _ _ q j G B hq hG hsq w254759 hB w639332
  have w273139 : w051846 j G = w381272 (j : 𝓞 F) G := rfl
  obtain ⟨hhom, -, -, w428092, -⟩ := w687051 (𝓞 F) (j : 𝓞 F) G
  have w227713 : Squarefree (map (algebraMap (𝓞 F) F) (w051846 j G)) := by
    rw [w273139, w428092, map_natCast]
    exact w642953 w687051 F _ _ hsq
  exact w367093 w232617 w875930 w278890 F q (w051846 j G) B hq (hhom q hG) w227713 w254759 hB w639332

end w439130.w906888.w042895
