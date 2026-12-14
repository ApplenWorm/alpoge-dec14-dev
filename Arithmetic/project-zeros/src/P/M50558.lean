module
public import P.M83858
public import P.M18644

@[expose] public section

noncomputable section

namespace w920300.Filter

open w920300.w047857

open Classical in
def w747023 (p : ℕ) : Finset (OnePoint (ZMod p)) := Finset.univ.image fun v : Fin 3 => v617641.v500975 p (v253188 v)

open Classical in
def w812163 (p : ℕ) (x : OnePoint (ZMod p)) : Fin 3 :=
  if x = v617641.v500975 p (v253188 0) then 0 else if x = v617641.v500975 p (v253188 1) then 1 else 2

end w920300.Filter
