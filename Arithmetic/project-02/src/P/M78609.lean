import P.M51939
import P.M22239
import P.M79737
import P.M11301
import P.M43305
import P.M48619
import P.M12923
import P.M25759
import P.M28997
import P.M94029
import P.M29356

namespace w439130.w618655
open w893729 w902588

structure w836271 : Prop where
  w393531 : w665828
  w101226 : w914970
  w752112 : w319587
  w941708 : w868326
  w502314 : w201844
  w547211 : w277477
  w255749 : w482730
  w516669 : w445758
  w400707 : w409251
  w149707 : w333553
  w672547 : w252993
  w816428 : w251623
  w329704 : w468617
  w058594 : w085379
  w858122 : w141053
  w958836 : w369094
  w133114 : w769395
  w240587 : w808117
  w031340 : w672558
  w635045 : w158273
  w346374 : w850319
  w764604 : w380478
  w804528 : w495903
  w213738 : w696709
  w014231 : w402948
  w945949 : w066444
  w632517 : w229476
  w837032 : w063110
  w778759 : w317058
  w604204 : w276543
  w573049 : w946177
  w761696 : w732313
  w684431 : w092461
  w704786 : w829942
  w529141 : w102981
  w902554 : w809116
  w850527 : w869616
  w909643 : w524359
  w289676 : w390727
  w725522 : w502872
  w460585 : w819972
  w771215 : w698761
  w307627 : w008567
  w579879 : w627205
  w957156 : w044327
  w158430 : w506178
  w207655 : w670420
  w899845 : w360975
  w159177 : w419465
  w457091 : w070198
  w758354 : w713101
  w479920 : w803676
  w569436 : w919319
  w928458 : w356914
  w841126 : w234913
  w961752 : w685757
  w086404 : w082374
  w224706 : w235295
  w410131 : w337396
  w414512 : w763815
  w144576 : w146576
  w651836 : w056094
  w783270 : w257830
  w407103 : w885228
  w676810 : w386183
  w726006 : w132831
  w332759 : w489486
  w415989 : w131863
  w811143 : w759987
  w507162 : w584158
  w153632 : w931908
  w458228 : w724596
  w395712 : w045460
  w701530 : w245076
  w173494 : w801283
  w413277 : w598309
  w905454 : w223725

theorem w836271.v175610 (h : w836271) (t : v483322) (o : v119115) (u : w034418.Dual) : w013036 :=
  have c := o.w537204.w482450
  have a := o.w537204.w246212
  have p := o.place
  have ty := h.w101226 t
  have co := h.w393531 t ty
  have ou := h.w752112 t ty co
  have cm := h.w502314 t co ou (h.w941708 t ty ou)
  have w302158 := h.w547211 t co cm
  have w233073 := h.w255749 t
  have li := h.w516669 t ty w233073 co cm w302158
  have al := h.w400707 t w233073 cm
  have w309973 := h.w149707 ty w233073 al
  have tr := h.w672547 t w309973
  have pd := h.w573049 c
  have w590779 := h.w761696 c pd
  have w153357 := h.w684431 c pd
  have w613781 := h.w704786 c w309973 tr
  have re := h.w529141 c pd w153357 w613781
  have w072722 := h.w902554 c pd w613781
  have kl := h.w909643 c w309973 tr pd w590779 w153357 w072722 (h.w850527 w309973 tr pd w153357 w613781 re)
  have w412269 := h.w346374 w309973 tr
  have w097175 := h.w764604 w412269
  have ce := h.w058594 t w233073
  have w654577 := h.w240587 t cm
  have w592866 := v999155.w862626 o.val.w762185 p
  have pb := h.w213738 (v425721.w430125 a u v425721.w283979 o.term.w453110)
    (v425721.w172511 (v425721.w285485 o.w537204.w128978 o.val.w739387 o.val.poly) v425721.w924221) ce
  have de := h.w635045 t ty w233073 cm w302158 ce (h.w958836 c a ce) h.w133114 w654577
    (h.w031340 t ty li ce pb (h.w858122 c a ce) w654577)
  have w877789 := h.w837032 p (v999155.w289224 p w592866) w309973 tr (h.w329704 t w233073 li al w309973 tr) (h.w632517 p w592866)
  ⟨w309973, tr, h.w816428 t w233073 li al w309973, pd, w590779, w153357, w613781, kl, h.w725522 c w309973 tr pd w590779 w153357 kl (h.w289676 c w309973 tr pd w590779 re w072722 kl),
    h.w460585 w309973 tr w613781, w412269, w097175, h.w804528 w412269 w097175, w877789, h.w778759 p (v425721.w478368 p) w412269 w877789,
    h.w604204 a p w592866 w309973 tr w412269 (h.w945949 p al w309973 tr de ce (h.w014231 p w592866 ce)) w877789⟩

open v999155 in
theorem w836271.v319415 (h : w836271) (o : v119115) (n : w013036) (l : Loc.v483322) (f : w273711) :
    w616450 ∧ w135607.w111760 :=
  have c := o.w537204.w482450
  have wo := h.w771215 o n
  have w344810 := h.w307627 o n
  have en := h.w957156 o n
  have li := h.w158430 o
  have mm := h.w207655 n.alg n.mon
  have st := h.w457091 o n wo w344810 (h.w579879 o n wo li) en li mm.1 mm.2
  ⟨h.w413277 (h.w173494 l) (w844262 o.term o.w946033 (w331569 c o.val.w308158)
      (w008882 o.term (w287711 o.term)) (w346445 c o.val.w308158 o.term.w581994)) st
      (h.w758354 o n (Loc.w529729 l) f wo w344810 en li (h.w899845 n.alg n.mon n.trop mm.1 mm.2)),
    h.w479920 o n (Loc.w529729 l).2.1 (w135607.w702164 o.w537204 o.w265628) (w135607.w616948 c) (w135607.index l) wo w344810 en li
      (h.w159177 n.alg n.mon n.trop mm.1 mm.2) st⟩

open v010040 in
theorem w836271.w286316 (h : w836271) (g : w303889.w486896) (sp : v234420.v602443) (s : v287062.w838211) (f : w002254)
    (pl : w660504) (d : w694208) (a : w616450) (mv : w135607.w111760) :
    w374723 ∧ w233065 ∧ w979106 :=
  have p := g.place
  have v := g.val
  have k := g.w690260
  have m := w315070 p
  have sl := h.w928458 p
  have w925231 := h.w961752 p sl
  have pi := h.w651836 v k.form k.eq
  have lo := h.w811143 g (h.w415989 g)
  have w379032 := (w303889.done g).1
  have ce := h.w407103 p v k.form
    (w109432 v m.pole (w762190 p v (w607284 v)) (w795097 v k.form) (w152170 p g.rat))
    (w983035 p k.form (w828076 v) (w092876 v (w607284 v)) (w460509 v) (w457199 v))
    (w781195 v g.rat k.form (w357282 v)) (h.w569436 p)
  have w821038 := h.w332759 p k.form (h.w144576 (h.w414512 p sl (h.w410131 d)) h.w841126 m.coords)
    (h.w726006 p m k.form (w708176 p) (w351034 p (w500011 p)) (h.w086404 p m w925231)
      (h.w783270 p k g.w399597 pi) (h.w676810 p m w925231 ce)) a
  h.w905454 f (v240138.done g.w593544 g.w482450 s)
    (h.w153632 g (Scheme.w945439 g.w593544 g.w482450) w379032 (h.w507162 g lo) pl w821038)
    (h.w701530 g w379032 (w135607.w670259 g.w593544 g.w482450 s) pl mv (h.w458228 g) (h.w395712 g sp pi lo))

end w439130.w618655
