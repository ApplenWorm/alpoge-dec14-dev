import P.M21329
import P.M47429
import P.M50038

namespace w439130.V.w121505
open w439130.V.v817492 w439130.V.w618655

structure w346391 : Prop where
  w620917 : w575420
  bounded : w450958
  parameters : ∀ a, w737740 a (w522146 a)^[81]
  w683356 : w564828.v879065.w735649
  w581994 : One.w635145
  minpoly : w214750.v879065.w082413
  w449595 : v665907.w472291
  quot : w426908 w332159
  tangent : w426908 w747220
  root : w426908 w805659.w210951

structure w287559 : Prop where
  w683356 : v875870.w110534
  dual : v875870.w945519
  w474366 : w953514 → w686567

structure w562058 : Prop where
  complement : v794786
  w486943 : w452515
  w662412 : w731405
  w993793 : w643908
  w016444 : w145589
  w915720 : w169027
  w881740 : w746684
  w457317 : w072897
  w474405 : w391450
  w999706 : w109960
  w668971 : w615395
  w539073 : w862641
  w399109 : w978856
  w259263 : w295280
  w635857 : w010373

structure w235954 : Prop where
  w623228 : w947183
  w793031 : w855693
  w810432 : w242247
  w722232 : w567339
  w267286 : w182755
  w374428 : w245711
  w938299 : w037203
  w140572 : w474686
  w365576 : w345948
  w598358 : w953514
  w454510 : w575116
  w752712 : w378137
  w702552 : w805642

theorem w116442 (t : v483322) (k : w346391) (s : w562058) : w168986 :=
  s.w399109
    (s.w999706 k.minpoly t.reg t.extension t.mult t.adjoin
      (s.w474405 k.bounded t.reg t.mult s.w993793
        (s.w016444 k.w620917 k.bounded k.parameters t.extension t.above)
        (s.w457317 t.reg t.extension t.mult s.w662412 s.w993793 t.lift t.basis
          (s.w915720 k.w683356 k.w581994 t.ball))
        (s.w881740 t.reg t.linear t.dependent)
        s.complement
        (s.w486943 k.w683356)))
    (s.w668971 k.w620917 k.bounded k.w449595 k.quot k.tangent k.root) (s.w539073 t.mult)

theorem w356809 (t : v483322) (k : w346391) (s : w562058) : w864398 :=
  ⟨s.w259263 t.reg t.extension t.above t.dependent (w116442 t k s), s.w635857 k.bounded (w116442 t k s)⟩

theorem w413909 (t : v483322) (k : w346391) (k' : w287559) (s : w235954) (h : w168986) :
    w182471 ∧ w732966 :=
  have transfer := s.w267286 k'.w683356 t.reg t.w399135
  have w667821 := s.w374428 k'.w683356 t.reg transfer
  have w474366 := k'.w474366 s.w598358
  s.w702552
    (s.w454510 k'.w683356 k'.dual t.reg s.w365576 w474366 (s.w793031 t.reg t.dependent) s.w810432
      (s.w722232 t.reg t.linear) w667821 (s.w938299 k'.w683356 t.reg t.linear transfer)
      (s.w140572 k'.w683356 k.w620917 k.bounded k.root t.reg t.dependent transfer)
      (s.w623228 k'.w683356 t.reg t.linear t.dependent))
    h (s.w752712 k'.w683356 k'.dual s.w365576 w474366 w667821)

end w439130.V.w121505
