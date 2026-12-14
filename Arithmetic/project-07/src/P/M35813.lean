import P.M42898
import P.M60708
import P.M37572
import P.M69720

namespace w439130.E.v798222
open w439130 w439130.E w439130.v896959

theorem w430051 (hH : w249131) (hV : w364037) (hI : w433673) (hN : w763579) (hQ : w520432) : w590723 :=
  fun n A h => hQ hH (hN hV hI) _ A (by positivity) h

theorem w397328 (hD : w344408 w497490.w780137) (hP : w537860 w933082) (h₁ : w248621) (h₂ : w301703) (h₃ : w735106)
    (hO : w872128 w949398) (hF : w797187 F.w288696) (hA : w292731) (hc : w957469)
    (w600782 : w364485) (xC : w928481) (cm : Computable v692232.w053105) (w292559 : Computable v692232.w807173)
    (hH : w249131) (hV : w364037) (hI : w433673) (hN : w763579) (hQ : w520432) :
    w351061.w593162 ∧ w351061.w553820 ∧ w351061.w635674 :=
  have h := w774558 hD hP h₁ h₂ h₃ hO hF hA hc w600782 xC (w175059 w391620 w179588)
    (w638065 w391620 w179588) cm w292559 (w430051 hH hV hI hN hQ)
  ⟨h.1, h.2, w155369 h.1⟩

end w439130.E.v798222
