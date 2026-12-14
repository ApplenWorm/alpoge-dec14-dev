import P.M28264
import P.M47570
import P.M40301
import P.M73391
import P.M34643
import P.M20939
import P.M39237
import P.M24782
import P.M06593
import P.M69408
import P.M79597
import P.M20158
import P.M94727
import P.M69310
import P.M63916

set_option autoImplicit false
namespace w740358
open w581521 w175273
structure w698149 : Prop where
  (a : w481439) (x : w037870) (y : w281848) (st : w810138.w468293) (w367541 : w810138.w468798.w153466) (w871141 : w810138.w468798.w964836) (w676138 : w174642.w846000) (en : w228282.w468798.w793860) (w555825 : A.w961230) (w965372 : w129794.w048350)
  (w200228 : w583124) (w318025 : w262357) (w749342 : w432984) (l1 : w436873) (w079641 : w968803) (w166225 : w093973) (w285968 : w291254) (w423515 : w390167) (w436026 : w257035) (fin : w930873) (w481204 : w882513)
  (w633310 : w823841) (min : w918717) (w228768 : w511574) (two : w616915) (w361913 : w477166) (w678970 : w492672) (w085643 : w790361) (w054659 : w385744) (dom : w390190) (aut : w781405)
  (w398010 : w594480) (den : w277387) (w474649 : w935359) (w963695 : w710694) (w038708 : w235611)
variable {k : ℕ} (b : w698149)
include b
theorem v817048 (lb : w084172 k) (w147498 : w228282.w468798.w306514 k) : w409063 k :=
  have w097175 := w236052 b.a
  have w914363 := w709586 lb b.a b.x
  have cl := w722492 lb b.a b.x b.y.wp b.y.wz b.st b.w367541 b.w871141 b.w676138
  have w965897 := w158399 lb b.a
  have al := w320139 lb b.a b.x w097175 b.w749342 b.l1 b.w079641 w914363 b.w423515 (w947982 lb b.a b.x b.w318025 b.l1 b.w079641 w914363 cl w965897)
  have as := w857754 b.a b.x b.w555825 w147498 b.en b.l1 b.w166225 b.w285968 b.w200228
  have ju := w560375 lb b.a b.x b.w749342 b.l1 b.w079641 b.w166225 w097175 as al
  have mk := w443035 lb b.a b.y
  have nb := w325830 b.a b.x lb b.y b.w079641 b.w085643 b.w054659 b.w678970 b.w749342 b.w436026 b.l1 b.w166225 w097175 w914363 al b.two ju b.w361913
  ⟨lb, w097175, w914363, cl, w965897, al, w084031 lb b.a b.w318025 w914363 al, w725938 b.a b.x b.w749342 b.l1 w097175 al, as, ju,
    w323873 lb b.a b.x b.w318025 b.w749342 b.l1 b.w285968 w914363 w097175 al, mk,
    fun S => w583026 lb b.a b.x b.y.conj b.w749342 b.w436026 b.l1 b.w079641 b.w166225 b.fin w097175 w914363 al b.w481204 b.w633310 S (mk S), w131841 b.aut b.a b.x,
    w389604 lb b.a b.x b.w965372 b.w318025 b.w749342 b.w423515 w097175 w914363 al b.dom b.aut b.w398010 b.den b.w474649 b.w963695, nb.1, nb.2⟩
theorem w971534 (f : w409063 k) (f' : w409063 (k + 1)) : w710034 (k + 1) :=
  have rel := w634715 f.lb b.a b.x b.y b.l1 f.w914363 f.alg b.w481204 b.two
  ⟨f', rel, w981778 f'.lb b.a b.x b.y b.w318025 b.w749342 b.l1 b.min b.w228768 f'.mod b.w633310 rel f'.w729383 f'.alg⟩
theorem v761038 (hk : 8 ≤ k) (f : w409063 k) (w425014 : w056784.w269973) (hb : w056784.w134636) (lc : ∀ g, w056784.w054713 k g (w228282.w642562.w603488 g)) (S : w911996)
    (w949345 : w360744 S) (sz : w999093 S) (w086941 : w483112 S) (w040329 : w650551 S) : w653445 k S ∧ w350316 k S := by
  have w465623 := w088024 f.lb b.a b.x (w074368 w425014 hk) (w849291 b.a.l lc) (w539633 hb (by omega)) b.w038708 f.mod f.w935624 f.w695730 S (f.w443035 S) (f.spec S) w949345 sz w086941 w040329
  refine ⟨w465623, fun g M l a => ?_⟩
  have h3 := v395425 l
  have b := ((S.C a.B.D).base M l.1 h3).1
  obtain ⟨𝒯, m⟩ := (f.mod g M l a.r a.𝔲 a.𝒟 h3 a.B _ _ _ b).1
  obtain ⟨ζ, z, s⟩ := f.spec S g M l a.r a.𝔲 a.𝒟 h3 a.B
  exact ⟨⟨𝒯, ζ, m, s, z, f.w059429 g M l a.r a.𝔲 a.𝒟 h3 a.B _ _ _ b, w465623 g M l a.r a.𝔲 a.𝒟 h3 a.B⟩⟩
end w740358
