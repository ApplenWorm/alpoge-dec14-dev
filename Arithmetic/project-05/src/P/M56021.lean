import P.M32890
import P.M96912
import P.M79809
import P.M99113
import P.M25880
import P.M25240

namespace w439130.w832602

open w439130 w439130.V w439130.V.w618655

def w685127 : ℕ → ℕ := w126701 w048771

theorem w355839 : w767388 w048771 :=
  (w451582 E.w858269 w949398 w041746 w054233).1.w812168 7

theorem w362527 : w805659.w602274 w685127 (w300917 w685127) := by
  have hH := (w451582 E.w858269 w949398 w041746 w054233).1
  have hle : ∀ b, w126701 (w126701^[3] (w347205 E.w858269 w949398)) b ≤ w048771 b := by
    intro b
    rw [← Function.iterate_succ_apply' w126701 3 (w347205 E.w858269 w949398)]
    exact hH.w375972 4 3 b
  have hS : w805659.w797880 w048771 :=
    w805659.w715003 w673938 w140429 Field.w164784 w805659.w632517
      w805659.w029522 hH w048771 hle
  have w513829 : v383889 (0 + 1) w048771 w685127 := by
    refine ⟨w355839, fun b => ?_⟩
    rw [zero_add, Function.iterate_one]
    exact le_of_eq (by unfold w685127; rfl)
  exact w805659.w775478 w048771 w685127 (v383889.lift w513829) hS w155143

theorem w989534 : w351061.w610495 :=
  w805659.w028592 _ _ w362527

end w439130.w832602
