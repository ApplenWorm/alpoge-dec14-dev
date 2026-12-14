import P.M00464
import P.M33800

noncomputable section
namespace w439130.v849713.w683542
open D Polynomial

variable {F : Type} [Field F]

theorem w586643 (L : Type) [Field L] [Algebra F L] {G : (w387038 F)[X]} (hG : G.Monic) (H : (w387038 F)[X]) :
    MvPolynomial.map (algebraMap F L) (v163401 G H) = v163401 (lift L G) (lift L H) :=
  w662468 (MvPolynomial.map (algebraMap F L)) hG H

end w439130.v849713.w683542
