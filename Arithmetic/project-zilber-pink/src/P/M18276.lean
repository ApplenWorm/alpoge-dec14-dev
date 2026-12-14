import P.M15101
import P.M96277
import P.M92028
set_option autoImplicit false

namespace w228282.G
open w810138
theorem w999005 (G : w486896) : w874812 := v008408 G.f.w079153 G.f.w586532
theorem w939274 (G : w486896) (F : w326116) (h : w811979) (b : w971503) : w378522 := w192269 G.f.w079153 F.w176739 h b
theorem w648420 (G : w486896) (F : w326116) (b : w971503) : w445206 := w873988 G.f.w079153 G.f.w586532 F.w051665 F.w176739 F.w055765 b
theorem w129648 (G : w486896) (F : w326116) (h : w811979) (b : w971503) : w493547 := w168255 G.f.w079153 G.f.w586532 F.w051665 F.w176739 h b
theorem w856152 (G : w486896) (F : w326116) (h : w811979) (b : w971503) : w183430 :=
  w305407 G.f.w079153 G.f.w586532 G.f.w613409 G.f.w391796 G.f.w888149 G.w385537
    (w645496.T.w002667 G.f.w079153 G.f.w758782 G.f.w613409 G.f.w173102 G.f.w223854 G.f.w391796 G.f.w978231) G.conj F.w057649 F.w051665 F.w176739 F.w751528 F.w556812 F.w207139 F.w717386
    h b (w939274 G F h b) (w129648 G F h b) (w648420 G F b)
theorem w401557 (G : w486896) (F : w326116) (h : w811979) (b : w971503) : w475022 := v271234 G.f.w079153 b (w939274 G F h b)
end w228282.G
