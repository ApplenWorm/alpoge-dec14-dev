import P.M43514
import P.M48298
import P.M98842
import P.M09430
import P.M79238
import P.M60030
import P.M95503
import P.M60583
import P.M46892

set_option autoImplicit false
namespace w837530.J
open w581521 w175273 w175273.w948981 w837530.Q
open w399838.K.v783589 w056784.J
theorem w876947 : w196953 6 (1 + 2) w861712 := v512875 (X := w656155) (fun F g em n D μ₀ h R N b s w314287 l => by
  obtain ⟨γ, r, B, 𝔲, e, s1⟩ := em n D μ₀ h R b s
  obtain ⟨e', s2, k⟩ := w549941.w079425 w115601 w173876 w085240 w769193.good F g n D μ₀ h γ r B 𝔲 e _ N s1 w314287 (l.trans (w576097 g R).le)
  have u : F (F R) ≤ w399838.w733626 F R := w805401 (m := 2) (n := 99) g (by norm_num) R
  exact ⟨γ, r, B, 𝔲, e', w092640.w302158 s2 u, fun M Λ a c => k M Λ a ((Nat.factorial_dvd_factorial u).trans c)⟩) v602423
theorem w963095 {S : w911996} (x : w743781 S) : w075803 := by
  have hx := w426023 (w251149.v102653 w115601 w303121 w001567 w085240 w397363 w921768) (up (w322294 x) 19 930) (w085229 x).1
  have w022064 := v512875 (X := (w028937 · S)) (Y := (w275580 · S)) (fun F g p => w816339.v343061 w115601 w173876 (w410677 ⟨⟩) w225675 (w046383.w635777 ⟨⟩) v206528
    (v821721.v331752 w399838.B.w398112.v957874) F S g p.nm) (w322294 x)
  have sz : w196953 6 1 w335099 := fun _ g _ => w678027.w645297 w115601 (w213977 ⟨⟩) (w752909 ⟨⟩) w085240 w399838.B.w398112.v957874 w581521.w234091.w475849.w409511 g
  have g := w399838.J.w834767 (m := 19) (by decide)
  obtain ⟨p, w087246, w105579, w358612, w862949, w343697, w330112⟩ := w464246 (up (w322294 x) 19 940) (w464246 (up w876947 19 940) (w464246 (up v453658 19 940) (w464246 (up (w085229 x).2 19 940)
    (w464246 (up hx 19 940) (w464246 (up w022064 19 940) (up sz 19 940)))))) _ g le_rfl
  exact w791585 w299695.v817048 (w200637 ⟨⟩) (w213977 ⟨⟩) (w752909 ⟨⟩) w944037.w684624 (w357100.opt w115601 (w728441 ⟨⟩) w173876.base
    (w213977 ⟨⟩) (w320363 ⟨⟩) (w752909 ⟨⟩) (w535044 ⟨⟩) (w410677 ⟨⟩) (w200637 ⟨⟩) (w022820 ⟨⟩) (w014437 ⟨⟩) (w834445 ⟨⟩) (w556175 ⟨⟩) (w190911 ⟨⟩) (w404698 ⟨⟩) (w168043 ⟨⟩)) w921768 w741975 p.w779923.tow265480
    (fun R r => (w399838.J.fin (by decide) (by decide) R r).trans (ack_mono_left R (by decide))) p.nm w087246 w105579 w358612 w862949 w343697 w330112
theorem w580392 (h : w386345.w632332) : w075803 := (w399838.w801752 (w494587.w039236 ⟨h⟩)).elim fun S n => w963095 (w458819 ⟨h⟩ S n)
end w837530.J
