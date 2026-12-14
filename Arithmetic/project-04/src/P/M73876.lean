import P.M98322
import P.M89577

noncomputable section

namespace w439130.w772194.v795747.w834107

open w439130.w772194.w782822

variable {N n R P : ℕ}

def v812463 (value : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (L : ℂ → Fin (n + 1) → v506607 P) (X : ℂ → v506607 N)
    (z : ℂ) : Matrix (Fin R) (Fin n) ℂ :=
  Matrix.of fun i a => L z a.succ ⬝ᵥ fun l => MvPolynomial.eval (X z) (value i l)

def w364656 (value : Fin R → Fin P → MvPolynomial (Fin N) ℂ)
    (h : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (L : ℂ → Fin (n + 1) → v506607 P) (X : ℂ → v506607 N)
    (z : ℂ) : Fin n → Fin n → ℂ :=
  fun a b => ((v812463 value L X z).conjTranspose * w177019 h (X z) * v812463 value L X z) a b

def w291105 (U : ℂ → Fin n → Fin n → ℂ) (c : ℂ → Fin n → v506607 R) (z : ℂ) (j : Fin n) : v506607 R :=
  ∑ a, U z j a • c z a

end w439130.w772194.v795747.w834107
