import P.M61363

noncomputable section

open Matrix

namespace w439130.w772194.w438592.w265599.w655506

variable {N R : ℕ}

def w237570 (s : Fin R → v506607 N) (c : Matrix (Fin R) (Fin R) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ i, ∑ k, c i k • vecMulVec (s k) (star (s i))

def w080445 (y : v506607 N) : Matrix (Fin N) (Fin N) ℂ := 1 - vecMulVec y (star y)

def w455640 (n : ℕ) (L : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (∑ α : Fin n → Fin N, (L.submatrix α α).det.re) / n.factorial

end w439130.w772194.w438592.w265599.w655506
