import P.M52049
import P.M32890

namespace w387988.w430892
open w439130 w439130.V w439130.V.w618655 w439130.w832602

private theorem w397912 : w767388 (w347205 E.w858269 w949398) :=
  (w451582 E.w858269 w949398 w041746 w054233).1

private theorem w220933 (i j k : ℕ) (h : i + j = k) :
    v383889 i (w439130.V.w618655.w126701^[j] (w347205 E.w858269 w949398)) (w439130.V.w618655.w126701^[k] (w347205 E.w858269 w949398)) :=
  ⟨w397912.w812168 j, fun b => le_of_eq (by rw [← h, Function.iterate_add_apply])⟩

theorem w722752 : w090191 := by
  have w573381 : w048771 = w439130.V.w618655.w126701^[7] (w347205 E.w858269 w949398) := rfl
  have w926297 : w767388 w048771 := by rw [w573381]; exact w397912.w812168 7
  have hsize : v074912.v602443 w048771 := by rw [w573381]; exact w673938 _ _ (w220933 3 4 7 rfl)
  have hquot : w332159 (w439130.V.w618655.w126701^[6] (w347205 E.w858269 w949398)) :=
    w140429 _ _ (v383889.lift (i := 0) (w220933 1 5 6 rfl))
  have w039738 : v074912.v602443 (w439130.V.w618655.w126701^[6] (w347205 E.w858269 w949398)) := w673938 _ _ (w220933 3 3 6 rfl)
  have hlift : Lift (w439130.V.w618655.w126701^[6] (w347205 E.w858269 w949398)) w048771 :=
    by rw [w573381]; exact v383889.lift (i := 0) (w220933 1 6 7 rfl)
  have w775088 : Field.w632519 w048771 := Field.w144316 _ _ hlift w039738 hquot
  have hlift' : Lift w048771 (w439130.V.w618655.w126701 w048771) :=
    v383889.lift (i := 0) ⟨w926297, fun b => by rw [zero_add, Function.iterate_one]⟩
  exact w090191.w470167 w850248.w130639 w850248.w122785
    (w798481.w226809 _ _ hlift' hsize w775088 w595178)

end w387988.w430892
