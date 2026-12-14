import P.M66158
import P.M85702
import P.M78115
import P.M05196
import P.M48587
import P.M23171
import P.M13471
import P.M68226
import P.M79303
import P.M82036
import P.M83245
import P.M48144
import P.M36699
import P.M43950
import P.M97712
import P.M26038
import P.M82110
import P.M38395
import P.M15728
import P.M15137
import P.M09750
import P.M82128
import P.M65246
import P.M65063

namespace w439130.w705092.w494574.w459383
open v256363

theorem w652370 : w836271 where
  erase := w521179
  w620653 := w835145
  w723875 := w099267
  w870055 := w169618
  w659157 := w803601
  w975185 := w105716
  w542300 := w804585
  w500294 := w365245
  w169191 := w604865
  w992376 := w990801

theorem w395860 : w731238 := by
  have o := Order.w652370
  have normalForm := o.normalForm
  have branch := o.branch normalForm
  have w957958 := o.w957958 normalForm branch (o.w850812 normalForm branch)
  have w348319 := o.w348319 normalForm branch
  have w091234 := o.w091234
  have w631696 := v256363.w866129 normalForm
  have w940264 := v256363.w624634 w631696
  have w514364 := v256363.w512718 normalForm branch w348319 w631696
  have w806804 := v256363.w642083 normalForm branch w091234 w631696 w514364
  have least := v256363.w056335 normalForm branch w631696
  have chain := v256363.w126372 normalForm branch w957958 w631696 least
  have w499007 := v256363.w333227 w957958 w631696 chain
  have w166049 := v256363.w724337 normalForm branch w631696 least
  have w231779 := v256363.w093041 normalForm branch w957958 w631696 chain
  have w378114 := v256363.w445467 normalForm w631696 w940264
  exact ⟨normalForm, branch, w957958, o.w871658 o.w932968, w091234, o.w367329, w631696, w940264,
    w806804, chain, w499007, w166049, w231779, w378114⟩

theorem w778486 : w514462 := w652370.top w395860

theorem w246779 : w958735 where
  w649264 := w395860.w631696
  carry := w395860.w940264
  lift d V _ _ ε π φ ε' h hd hf := w778486.w500294 d V ε π φ ε' h hf fun i hi => absurd hi (hd i)
  w560707 := w917815 w395860.normalForm w395860.branch w395860.w631696 w395860.chain w395860.w166049
  flat := w386964 w395860.w631696 w395860.w940264 w395860.chain
  fix := w490515 w395860.normalForm w395860.branch w395860.w631696 w395860.chain w395860.w166049
  twist d V _ _ ε m col φ l _ := w778486.w542300 d V ε m col φ l
  group d V _ _ ε v h := w778486.w992376 d V ε v h.2

end w439130.w705092.w494574.w459383
