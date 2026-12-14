import P.M13189
import P.M90107
import P.M90275
import P.M18505
import P.M12395
import P.M52930
import P.M08133
import P.M67985

namespace w439130.w893729

open w902588 v010040

structure v775441 : Prop where
  w549785 : w803167
  line : w032377 → w606030
  inter : w032377 → w606030 → w527474
  w408651 : w032377 → w803167 → w324180 ∧ w904736
  sheaf : w032377 → w606030 → w440473.w420940 → w527474 → w324180 → w904736 → w101886
  val : w325526 → v436139 → w984841.w682758 → w984841.w387482 → Val.v602443
  cert : Loc.v483322 → v349236

structure w622921 : Prop where
  place : w110534
  w998275 : w110534 → w922262
  w690260 : w325526 → w110534 → Val.v602443 → w922262 → w727153
  core : w325526 → w110534 → w922262 → w727153 → v010040.Core
  term : w900823 → w984841.w682758 → Val.v602443 → w110534 → w034418.Dual → v425721.v602443
  w946033 : w325526 → w984841.w387482 → Val.v602443 → v234420.v602443
  data : w032377 → w845019 → Val.v602443 → w110534 → v425721.v602443 → v234420.v602443 → v349236 → w101886 → v724242 ∧ w679644
  w271195 : w110534 → w922262 → v010040.w527779 → v010040.Core → w723644 →
    (v724242 → w887588) ∧ (w679644 → w994404)

theorem v775441.w727006 (g : v775441) (k : w032377) : Val.v602443 := g.val k.w482450 k.pairing k.w128978 k.w702554

theorem v775441.w024736 (g : v775441) (k : w032377) (s : w440473.w420940) : w101886 :=
  g.sheaf k (g.line k) s (g.inter k (g.line k)) (g.w408651 k g.w549785).1 (g.w408651 k g.w549785).2

theorem v113546 (g : v775441) (a : w622921) (k : w032377) (n : w845019) (u : w034418.Dual) (s : w440473.w420940)
    (d : w723644) : w887588 ∧ w994404 :=
  have v := g.w727006 k
  have m := a.w998275 a.place
  have c := a.w690260 k.w482450 a.place v m
  have r := a.data k n v a.place (a.term k.w246212 k.w128978 v a.place u) (a.w946033 k.w482450 k.w702554 v)
    (g.cert (Loc.w564485 k (g.line k) v)) (g.w024736 k s)
  have e := a.w271195 a.place m c.form (a.core k.w482450 a.place m c) d
  ⟨e.1 r.1, e.2 r.2⟩

end w439130.w893729
