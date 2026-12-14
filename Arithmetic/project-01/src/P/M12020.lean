import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w018216

open Polynomial NumberField

variable {L : Type} [Field L] [NumberField L]

def v633096 (u u' : Fin 2 → L) : L := u 0 * u' 1 - u 1 * u' 0

noncomputable def w956019 (w : FinitePlace L) (u : Fin 2 → L) : ℝ := max (w (u 0)) (w (u 1))

noncomputable def v157470 (w : FinitePlace L) (u u' : Fin 2 → L) : ℝ :=
  w (v633096 u u') / (w956019 w u * w956019 w u')

noncomputable def w202979 (D : ℕ) (w : FinitePlace L) (p : ℕ) (u u' : Fin 2 → L) : ℝ :=
  Real.log (max 1 (v157470 w u u' ^ D / w (p : L)))

end w018216
