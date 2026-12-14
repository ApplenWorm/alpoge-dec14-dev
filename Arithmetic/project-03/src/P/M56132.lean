module
public import P.M10391

@[expose] public section

noncomputable section
namespace w439130.v447140
open MvPolynomial

def w505077 (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℤ :=
  aeval (![C a * X 0 + C b * X 1, C c * X 0 + C e * X 1] : Fin 2 → MvPolynomial (Fin 2) ℤ) F

end w439130.v447140
