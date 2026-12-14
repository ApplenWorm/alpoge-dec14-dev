import P.M02387

noncomputable section
namespace w403962.w180618.w683542
open w439130
open D Polynomial

variable {F : Type} [Field F]

def w667821 (u v : F) : MvPolynomial (Fin 3) F →ₐ[F] (w387038 F)[X] :=
  MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0) + Polynomial.C
      (MvPolynomial.C u) * Polynomial.X,
    Polynomial.X, Polynomial.C (MvPolynomial.X 1) + Polynomial.C (MvPolynomial.C v) * Polynomial.X]

def w043798 (G : MvPolynomial (Fin 3) F) (u v : F) : (w387038 F)[X] :=
  Polynomial.C (MvPolynomial.C (MvPolynomial.eval ![u, 1, v] G)⁻¹) * w667821 u v G

def v080867 {L : Type} [Field L] (H : (w387038 L)[X]) (x y z : L) : L :=
  H.eval₂ (MvPolynomial.eval ![x, z]) y

def lift (L : Type) [Field L] [Algebra F L] (H : (w387038 F)[X]) : (w387038 L)[X] :=
  H.map (MvPolynomial.map (algebraMap F L))

end w403962.w180618.w683542
