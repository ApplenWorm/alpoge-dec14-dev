import P.M25194
import P.M16693
import P.M92092
import P.M73233
import P.M85917
import P.M76870
import P.M95899
import P.M30608
import P.M29202
import P.M30267
import P.M67177
import P.M54200
import P.M08486
import P.M84548
import P.M82876
import P.M94691
import P.M90624
import P.M44814
import P.M24198
import P.M32862
import P.M11512
import P.M46102
import P.M19291
import P.M21377
import P.M43911
import P.M42576
import P.M93061
import P.M78901
import P.M47828

namespace w439130.w534333
open w439130.V w439130.V.w618655

theorem w652370 : w836271 :=
  ⟨w820585, w601677, w356591, w189198, w703011,
    w777182, w874697, w387758, w408212, w910235,
    w518908, w590617, w662403, w666656, w172954,
    w697949, w765085, w262446, w325572, w383350,
    w220517, w225254, w902236, w584593, w496187,
    w965107, w029889⟩

theorem v940478 : w451509 := w507086 w652370

theorem w011347 : w386600 fun g => ack 17 (g + 5) := by
  intro g P T m k N f p q hf hd hp hq F _ _ y hy
  refine (v940478.1.2.1 g P T m k N f p q hf hd hp hq F y hy).imp
    (w056610.w637777.w211533 (w941856 g)) fun h => h.trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (w941856 _))
    (add_nonneg zero_le_one (w056610.w637777.w441119 F))

theorem w206605 : w910345 fun g => ack 17 (g + 5) := by
  intro g P T m f hf hd hi F _ _ y hy
  refine (v940478.1.2.2.1 g P T m f hf hd hi F y hy).imp
    (w056610.w637777.w211533 (w941856 g)) fun h => h.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (w941856 _)) (w056610.w010690.w337037 P y)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (w941856 _))
      (add_nonneg zero_le_one (w056610.w637777.w441119 F))

theorem w805179 : w052580.w513902 fun g => ack 17 (g + 5) := by
  intro g k _ _ θ V b hb n m T f w t hθ hg ht hw hf w619423 F _ _ _ x hx hxb
  refine (v940478.1.2.2.2 g k θ V b hb n m T f hθ hg ht hw hf w619423 F x hx hxb).imp
    (w056610.w637777.w211533 (w941856 g)) fun h => h.trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (w941856 _))
    (add_nonneg zero_le_one (w056610.w637777.w441119 F))

theorem w602599 : w052580.w610358 := w052580.w701184 _ w805179

end w439130.w534333
