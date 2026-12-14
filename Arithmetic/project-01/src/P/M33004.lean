import P.M84160
import P.M83425
import P.M25686

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w731238.w151598
open w357961 w357961.w075803 w357961.w560388 w357961.w560388.w779380 w439130.w906888

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {dep : ι → ℕ}

def w268456 (ξ : w672285 W n) (E : G.w536022 dep → w131897 → ZMod (p ^ n)) (y : ι → v608917 p)
    (T : Finset (w846893.v973332 dep)) : W.M.F :=
  ξ E (Matrix.of (G.v099498 dep y fun α => Pi.single α 1)) (G.wt dep (w344779 T) 0)

end w439130.w906888.w731238.w151598
