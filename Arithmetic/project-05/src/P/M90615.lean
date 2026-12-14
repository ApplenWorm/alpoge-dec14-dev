import P.M17180
import P.M06993
import P.M53563
import P.M32179
import P.M13051
import P.M40076
import P.M22014
import P.M07435
import P.M81174
import P.M28580
import P.M40608
import P.M60974
import P.M67024

namespace w439130.w000119.v692232

theorem w568179 (q : ℕ) : w316428 q (w697493 q) (w671148 q) (w634447 q) :=
  w151361 (w974514 (w458022 w578031) w987830) (w103239 w961674 w656437)
    (fun q l => w439130.E.v692232.w727035.w162354 2 q _ _ l
      (w439130.E.v692232.w727035.w128818 2 (q + 1) (w030278 q) (w521774 q) (w500101 q).1 (w500101 q).2 l))
    (fun S N => w439130.E.v692232.w727035.w966926 S N) q

theorem w431598 (q : ℕ) : Computable (w671148 q) := (w265874 q).1

theorem w980990 (q : ℕ) : Computable (w634447 q) := (w265874 q).2

theorem w788336 :
    Computable (w671148 3) ∧ Computable (w634447 3) ∧ w316428 3 (w697493 3) (w671148 3) (w634447 3) :=
  ⟨w431598 3, w980990 3, w568179 3⟩

end w439130.w000119.v692232
