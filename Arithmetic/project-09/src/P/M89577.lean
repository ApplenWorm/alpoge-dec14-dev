import P.M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w439130.w772194.w782822

variable {N n R : ℕ}

def v812463 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (L : ℂ → Fin (n + 1) → v506607 N) (X : ℂ → v506607 N)
    (z : ℂ) : Matrix (Fin R) (Fin n) ℂ :=
  Matrix.of fun i a => L z a.succ ⬝ᵥ fun l => MvPolynomial.eval (X z) (σ i l)

def w177019 (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (y : v506607 N) : Matrix (Fin R) (Fin R) ℂ :=
  Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2) / (w142498 y : ℂ)) (c i j)

def w364656 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (L : ℂ → Fin (n + 1) → v506607 N) (X : ℂ → v506607 N) (z : ℂ) : Fin n → Fin n → ℂ :=
  fun a b => ((v812463 σ L X z).conjTranspose * w177019 c (X z) * v812463 σ L X z) a b

def w482464 (U : ℂ → Fin n → Fin n → ℂ) (B : ℂ → Fin n → v506607 N) (z : ℂ) (j : Fin n) : v506607 N :=
  ∑ a, U z j a • B z a

end w439130.w772194.w782822
