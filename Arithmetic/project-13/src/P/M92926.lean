import P.M69152
import P.M85888

open scoped BigOperators
noncomputable section
namespace w439130.w000119
open MvPolynomial NumberField w439130.v896959 w439130.F
open w357961.w560388.w574028 (ex)

def w381272 {R : Type} [CommRing R] (j : R) (G : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  aeval ![X 0 - C j * X 1, X 1] G

end w439130.w000119
