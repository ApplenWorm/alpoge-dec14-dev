import P.M61363
import P.M89577

noncomputable section

namespace w439130.w772194.w243892

open w782822

variable {N R : ℕ}

def w892567 (y : v506607 N) (l : Fin N) : v506607 N :=
  fun k => (if l = k then 1 else 0) - y l * star (y k) / (w142498 y : ℂ)

def v668546 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (y : v506607 N) : ℝ :=
  (∑ l, w098123 (w177019 c y) fun i => w892567 y l ⬝ᵥ fun k => MvPolynomial.eval y (σ i k)) / w142498 y

end w439130.w772194.w243892
