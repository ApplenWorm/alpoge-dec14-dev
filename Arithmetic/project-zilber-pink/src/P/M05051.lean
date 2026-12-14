import P.M99653
import P.M39382
import P.M46061
import P.M91825
import P.M83495
import P.M34483
import P.M35688
import P.M63974
import P.M50928
import P.M24570
import P.M92399
import P.M40409
import P.M78784
import P.M99140

set_option autoImplicit false
namespace w175273.v074069

theorem w677957 (a : w481439) (x : w037870) (y : w281848) : w930257 :=
  have pt := v074069.w715738 a
  have b := w910061 a.l.w057649
  have t := w248306 a b pt
  have f := w676138 b a.l.w057649 a.l.w751528 pt w886607.w759413
  w622782 a (w811387.w996675 a y) b pt (w574571.w365333 a pt t) f
    (v452230 ⟨a.G.f.w586532, a.G.f.w524808, a.l.w057649, a.l.w051665, a.l.w176739, a.l.w751528⟩ a.l.w556812 a.G.f.w075484 a.b.hB1 a.b.w860498 a.a.w942531 b t f)
    (w189078.v799816 a b pt t f w886607.w814753 S.v905798) (Eq.w228561 a b pt) (v071449.w495388 x.cone S.w960598.w244467 S.v905798)
theorem w484619 (a : w481439) (d : w930257) : w079308 := w666720
  (w228282.v542856.w685956 a.G.f a.l.w057649 a.l.w051665 a.l.w176739 a.l.w751528 a.l.w556812 a.l.w207139 a.l.w735422 a.k.w705197 a.b.hB1 a.b.w043067 a.b.w860498 a.b.w409611
    a.b.w866508 a.b.w946606 a.b.w817102 a.a.w942531)
  (w228282.v542856.w109273 a.G.f a.l.w057649 a.l.w051665 a.l.w176739 a.l.w751528 a.l.w556812 a.l.w207139 a.l.w717386 a.l.w447628 a.l.w966735 a.k.w705197 a.b.hB1 a.b.w043067
    a.b.w860498 a.b.w866508 a.b.w946606 a.b.w817102 a.a.w942531) d
theorem w083731 (a : w481439) (x : w037870) (y : w281848) : w079308 := w484619 a (w677957 a x y)

end w175273.v074069
