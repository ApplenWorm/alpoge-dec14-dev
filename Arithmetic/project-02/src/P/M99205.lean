import P.M68446
import P.M57962
import P.M86930
import P.M96774
import P.M11465
import P.M99874
import P.M51600
import P.M40904
import P.M66991
import P.M33817
import P.M55280
import P.M24206
import P.M25251
import P.M27863
import P.M00116

namespace w439130.w902588

theorem v208223 : v741353 :=
  ⟨w588273, w277209, fun c a => (w984841.done c a).2.2, v349236.done, w880667.done, w281130.done,
    fun G _ _ _ => ⟨(w984841.done G.w482450 G.w246212).2.1, (w984841.done G.w482450 G.w246212).1⟩, v581810.done, Height.done,
    v878938.done, w526801.done, Pair.done, w647378.done⟩

theorem v357201 : w283650 := v208223.v357201

open w647378 in
theorem w537204 : v819083.w032377 :=
  have c := w588273
  have p := v357201.pairing
  have a := w749697 c
  have e : w541819 := ⟨a, w658357 c a, w801989 c a (w658357 c a), w193816 c w955734 a⟩
  ⟨c, p, w955734, w050806 c, e, w037487 c, w320330 e, w038796 c w166787, w666968 c p, w961877 c p,
    w713793 (w241089 c w955734 e) (w037487 c), w471884⟩

theorem v003542 : v819083.w434236 ∧ v819083.w881516 ∧ v819083.w088366 ∧ w277112 := v819083.done w537204 v357201.bound

end w439130.w902588
