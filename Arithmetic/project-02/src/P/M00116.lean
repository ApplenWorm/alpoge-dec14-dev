import P.M68446
import P.M19722
import P.M23918
import P.M71971
import P.M44282

namespace w439130.w902588.v262029

theorem done (h : v741353) : w418154 ∧ w270799 ∧ w845019 ∧ w900823 ∧ w738162 :=
  have c := h.w482450
  have a := h.w246212 c
  have G : w186652 := ⟨c, a, h.w139762 c a⟩
  have K := h.loc G
  have W := (h.w382262 G K).1
  have m := (h.w129552 G K W).1
  have r := h.v357201
  ⟨w709061 a, w693592 (w709061 a) r.w050415 r.connected,
    w902589 c a m W.w382262 W.w268282 r.w614348 r.w050415 r.w439052 (w066418 c m W.w382262 W.w268282 r.connected)
      (w689499 G K (h.nodal G K W m).2), a, W.w382262⟩

end w439130.w902588.v262029
