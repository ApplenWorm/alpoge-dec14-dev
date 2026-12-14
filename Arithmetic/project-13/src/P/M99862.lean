import P.M35333
import P.M66684
import P.M24916

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w514021
open w357961 NumberField w439130.w906888 w439130.w906888.w682013 w357961.w904492

def w453264 {R : Type} [CommRing R] (s : R) : Matrix (Fin 2) (Fin 2) R := !![1, s; 0, 1]

def w903616 {A : v166225} {k : ℕ} (E : A.B.w494126 k) (s : A.v129527) (e : ℕ) : A.M.Sub (Fin e) :=
  (E.w915440 e).map (v341367 (w741098 (w453264 s) e))

end w439130.w906888.v602443.w514021
