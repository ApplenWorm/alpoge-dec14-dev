import P.M39105

noncomputable section
namespace w403962.w578840
open w439130 w439130.w845435
open NumberField Polynomial IntermediateField Module w439130.D

variable {R : Type*} [CommRing R]

def w691968 (G : MvPolynomial (Fin 2) R) : R[X][X] :=
  MvPolynomial.eval₂ ((C : R[X] →+* R[X][X]).comp (C : R →+* R[X])) ![C X, X] G

def w529409 (δ : ℕ) (e : R) (p : R[X]) : R[X] :=
  ∑ k ∈ Finset.range (δ + 1), C (p.coeff k) * (C e * X + 1) ^ k * X ^ (δ - k)

def w080843 (δ : ℕ) (e : R) (G : MvPolynomial (Fin 2) R) : R[X][X] :=
  X ^ (w691968 G).natDegree + ∑ j ∈ Finset.range (w691968 G).natDegree,
    C (w529409 δ e ((w691968 G).coeff j) * w529409 δ e
        (w691968 G).leadingCoeff ^ ((w691968 G).natDegree - 1 - j)) *
      X ^ j

end w403962.w578840
