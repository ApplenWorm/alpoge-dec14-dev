module
public import P.M77348

@[expose] public section

noncomputable section

open w563048.V IntermediateField
open scoped WithZero

namespace w655421

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

def w028238 (P : v921748 k F) (g : F) : ℕ → F
  | 0 => g
  | n + 1 => (w028238 P g n - algebraMap k F (P.ev (w028238 P g n))) / P.u

def w460630 (P : v921748 k F) (g : F) : k :=
  let N : ℕ := (-P.v121985 g).toNat + 1
  P.ev (w028238 P (g * P.u ^ N) (N - 1))

variable (k) in
def v711957 (x : F) (P : v921748 k F) (h : F) : k := w460630 P (h * w093574 k P.u x)

end w655421
