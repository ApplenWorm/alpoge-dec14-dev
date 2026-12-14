import P.M98206
import P.M05632
import P.M58490
import P.M93614
import P.M46760
import P.M27523
import P.M11823
import P.M76893
import P.M29070
import P.M65448
import P.M71913

namespace w239205.T

open Complex Matrix w242173.K

abbrev w486047 := V (Fin 2)

abbrev v773960 := Matrix (Fin 2) (Fin 2) ℂ

def w875373 : Fin 6 → w529675 (Fin 2) 2 := ![(![1, 0], ![1, 0]), (![1, 0], ![1, 1]), (![0, 1], ![0, 1]),
  (![0, 1], ![1, 1]), (![1, 1], ![1, 0]), (![1, 1], ![0, 1])]

noncomputable def v674267 (i : Fin 6) : w486047 := v749107 (w875373 i)

noncomputable def v728589 (Ω : v773960) (i : Fin 6) (a : w486047) : ℂ := w385834 Ω (a + v674267 i) * w385834 Ω (a - v674267 i)

end w239205.T
