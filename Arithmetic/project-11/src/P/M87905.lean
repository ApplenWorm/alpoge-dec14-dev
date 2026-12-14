import P.M61093
import P.M93716

noncomputable section
namespace w403962.w180618.w683542
open w439130
open D Polynomial

variable {F : Type} [Field F]

theorem w586643 (L : Type) [Field L] [Algebra F L] {G : (w387038 F)[X]} (hG : G.Monic) (H : (w387038 F)[X]) :
    MvPolynomial.map (algebraMap F L) (v163401 G H) = v163401 (lift L G) (lift L H) :=
  w662468 (MvPolynomial.map (algebraMap F L)) hG H

end w403962.w180618.w683542
