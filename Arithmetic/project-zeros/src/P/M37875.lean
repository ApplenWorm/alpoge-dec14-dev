module
public import P.M81139

@[expose] public section

noncomputable section

namespace w920300.w403676.v774328.w175802

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466

variable {K : Type} [Field K] {M : w322504.{0} K}

def w223023 (q w669257 k : ℕ) (A : M.Sub (Fin (2 * w669257))) : M.Sub (Fin q) :=
  A.map (w165934 ((X : K[X]) ^ k) (2 * w669257) q) ⊔ (w459726 (0 : M.F) q).step ((k + 2 * w669257 : ℕ) : ℝ)

end w920300.w403676.v774328.w175802
