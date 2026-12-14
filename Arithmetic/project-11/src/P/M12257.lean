import P.M56208
import P.M43398
import P.M69720
import P.M37572
import P.M16913
import P.M52765
import P.M35142
import P.M19411
import P.M52901
import P.M60423
import P.M67325
import P.M49346
import P.M46913
import P.M67618
import P.M12414
import P.M49762
import P.M20152
import P.M98566
import P.M09804
import P.M70568
import P.M71213
import P.M40421
import P.M57086
import P.M52152
import P.M39416
import P.M71222
import P.M19507
import P.M85444
import P.M63685
import P.M92495
import P.M25325
import P.M63654
import P.M77880
import P.M41964
import P.M42130
import P.M49589
import P.M24328
import P.M03347
import P.M08104
import P.M64674
import P.M10590
import P.M53338
import P.M59566
import P.M64803
import P.M28638
import P.M58368
import P.M89810
import P.M44472
import P.M71628
import P.M82449
import P.M58293
import P.M74306
import P.M37572
import P.M68965

namespace w403962.w560503
open w439130 w439130.v447140 w439130.v447140.v804606
open w439130.E

def w401943 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := w761581
    (w135238 (w893043 w658245 w693281.w713114)
    w854341)

def w772914 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := w298913 w401943

def w252209 (n R d t : ℕ) : ℕ :=
  max (w543805 w401943 w029046 (w326984 w426207) (w004418 w029046) (fun _ _ d =>
      d) w112560 n R d t) (w494386 n)

theorem w805172 : w036075 :=
  w350477 w905132 w083629 w891132
      w116947
  w040499 w798526 w819788

theorem w769608 : w135572 w854341 :=
  w024915 _ _ _ w090817
    (w431141 (w888756 w561006 w476106)
      w416247)
    (w999449 w659666 w961118 w238460) w775917
        w449849 w476106

theorem w978477 : w425427 (w326984 w426207) :=
  w425562 w635485 w737791

theorem w100439 : w750765 w029046 := w142452 w635485

theorem w199536 : w191038 (w004418 w029046) := w218146 w100439

section

theorem w537819 : w950044 :=
  w088079 w805172 w451207 w811882 w040499

theorem w660335 : w065262 w401943 :=
  w642624 w540990 w693281.w631426
      w530777 w657409
      w157350
    w506782 w769608 (w537819)
        w284263

theorem w353223 : w155753 w772914 := w210885 _ (w660335)

theorem w195239 : w609771 (w543805 w772914 w029046 (w326984
    w426207) (w004418 w029046) (fun _ _ d => d) w112560) :=
  w502117 (w353223) w173045 w045777 w756813 w100439
      w978477 w223864 w502564 w872048 w316363 w199536
          w142247 w919296 w182257
    w402018

theorem w132551 : w981469 := fun n R d t hn => ⟨_, w195239 n R d t hn⟩

theorem w085965 : w243343 (w071847 w772914 w029046 (w326984
    w426207) (w004418 w029046) (fun _ _ d => d) w112560 w412438) :=
  w963973 (w353223) w173045 w045777 w756813 w100439
      w978477 w223864 w502564 w872048 w316363 w199536
          w142247 w919296 w182257
    w402018 w067723 w857019
    w926717 w892338 w983507

theorem w372598 : w835405 := fun n R d t hn => ⟨_, w085965 n R d t hn⟩

theorem w151006 : w824932 (w543805 w772914 w029046 (w326984
    w426207) (w004418 w029046) (fun _ _ d => d) w112560) w754176 :=
  w090685 (w353223) w173045 w428890 w756813 w100439
      w978477 w223864 w502564 w872048 w316363 w199536
          w070808 w919296
    w182257 w402018 w164605

theorem w694353 : w546890 :=
  ⟨w754176, fun n R d t hn => ⟨_, w151006 n R d t hn⟩⟩

theorem w989874 : w748405 (w543805 w401943 w029046
    (w326984 w426207) (w004418 w029046) (fun _ _ d => d) w112560) w494386 :=
  w898170 (w660335) w890890 w689525 w756813
      w100439 w978477 w223864 w502564 w872048 w316363
          w199536 w070808
    w919296 w182257 w402018

theorem w047788 : w054504 :=
  ⟨w494386, fun n R d t hn => ⟨_, w989874 n R d t hn⟩⟩

theorem w047371 : w790070 (w252209) :=
  w660306 (w660335) w890890 w689525 w756813
      w100439 w978477 w223864 w502564 w872048 w316363
          w199536 w070808
    w919296 w182257 w402018 w164605

theorem w263404 : w100287 := fun n R d t hn => ⟨_, w047371 n R d t hn⟩

theorem w679012 : w634511 (w662709 w401943 w029046
    (w326984 w426207) (w004418 w029046) w112560) :=
  w426400 (w660335) w890890 w239715 w756813
      w100439 w978477 w223864 w502564 w872048 w316363
          w199536 w402018
    w017003

theorem w271902 : w788290 := fun n d t hn => ⟨_, w679012 n d t hn⟩

theorem w470474 : w518217 (w645805 (w662709 w401943 w029046 (w326984
    w426207) (w004418 w029046) w112560)) :=
  w972596 (w679012) w797762
      w021305 w650896
    w645750

theorem w468344 : w493421 := fun n d t hn => ⟨_, w470474 n d t hn⟩

theorem w564362 : w006829 (w559087 (w252209) w830894) :=
  w999525 (w047371) w496516 w930404
      w899165 w645750

theorem w527280 : w875747 := fun n q d t hn => ⟨_, w564362 n q d t hn⟩

end

theorem w459390 : Computable w693281.w713114 := v798222.w175059 v798222.w391620
    v798222.w179588

theorem w904005 : Computable (w893043 w658245
    w693281.w713114) :=
  show Computable
      fun k => (w658245 (w693281.w713114 k) + 1) *
        (w693281.w713114 k + 1) from
    w040872 (w947723 (w612099.to_comp.comp w459390) (w004186 1)) (w947723 w459390
        (w004186 1))

theorem w721224 : Computable fun p : ℕ × ℕ × ℕ => p.1.choose 2 :=
  (v852821 (w040872 Computable.fst (v425271 Computable.fst (w004186 1))) (w004186 2)).of_eq
    fun p => (Nat.choose_two_right p.1).symm

theorem w000141 : Computable fun p : ℕ × ℕ × ℕ => w029046 p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ => 6 * ((p.1 + 1) ^ 2 * (p.2.2 + 1) ^ 2 * (p.2.1 ^ p.1 + p.2.2
      + 2)) from
    w040872 (w004186 6) (w040872 (w040872 (v100079 (w947723 Computable.fst (w004186 1)) (w004186 2))
      (v100079 (w947723 (Computable.snd.comp Computable.snd) (w004186 1)) (w004186 2)))
      (w947723 (w947723 (v100079 (Computable.fst.comp Computable.snd) Computable.fst) (Computable.snd.comp
          Computable.snd))
        (w004186 2)))

theorem w975888 :
    Computable fun p : ℕ × ℕ × ℕ => w326984 w426207 p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ => 2 ^ p.1 * p.1 + p.1 ^ 2 + p.1 * (2 * p.2.2 * (p.2.2 +
      1)) from
    w947723 (w947723 (w040872 (v100079 (w004186 2) Computable.fst) Computable.fst) (v100079 Computable.fst (w004186 2)))
      (w040872 Computable.fst (w040872 (w040872 (w004186 2) (Computable.snd.comp Computable.snd))
        (w947723 (Computable.snd.comp Computable.snd) (w004186 1))))

theorem w232435 : Computable fun p : ℕ × ℕ × ℕ => w004418 w029046 p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ =>
      p.1 * w029046 p.1 p.2.1 p.2.2 + 16 * (p.2.1 ^ p.1 + 1) * 2 ^ p.1 * (p.1 + 1) ^ 3 from
    w947723 (w040872 Computable.fst w000141)
      (w040872 (w040872 (w040872 (w004186 16) (w947723 (v100079 (Computable.fst.comp Computable.snd) Computable.fst)
          (w004186 1)))
        (v100079 (w004186 2) Computable.fst)) (v100079 (w947723 Computable.fst (w004186 1)) (w004186 3)))

theorem w474045 : Computable fun p : ℕ × ℕ => w830894 p.1 p.2 :=
  show Computable fun p : ℕ × ℕ => 2 * (p.1 + 1).factorial * p.2 ^ (p.1 + 2) from
    w040872 (w040872 (w004186 2) (w970657 (w947723 Computable.fst (w004186 1)))) (v100079 Computable.snd
        (w947723 Computable.fst (w004186 2)))

theorem w486281 : Computable w112560 :=
  show Computable fun d : ℕ => 2 * d + 2 from w947723 (w040872 (w004186 2) Computable.id) (w004186 2)

theorem w593964 : Computable w412438 :=
  show Computable fun d : ℕ => 2 * d.factorial ^ 2 + 2 * d.factorial * d ^ 2 * (d + 2) from
    w947723 (w040872 (w004186 2) (v100079 (w970657 Computable.id) (w004186 2)))
      (w040872 (w040872 (w040872 (w004186 2) (w970657 Computable.id)) (v100079 Computable.id (w004186 2)))
        (w947723 Computable.id (w004186 2)))

theorem w642776 : Computable fun p : ℕ × ℕ × ℕ => (fun _ _ d => d) p.1 p.2.1 p.2.2 :=
  Computable.snd.comp Computable.snd

section

theorem w173063 :
    Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => w401943 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  w842471 _ w854341 w904005 w957811

theorem w154386 :
    Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => w772914 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  w947723 (w720483 (C := w401943) w173063 Computable.fst (Computable.fst.comp
      Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (w947723 (w040872 (w004186 2) (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
          Computable.snd))))
        (w004186 1))
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))
    (w040872 (w004186 2) (w947723 (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
        Computable.snd)))
      (w004186 1)))

theorem w250126 :
    Computable fun p : ℕ × ℕ × ℕ => w662709 w401943 w029046 (w326984
        w426207) (w004418 w029046) w112560 p.1 p.2.1 p.2.2 :=
  w552764 (Cₛ := fun _ _ _ => 0) w173063 w000141 w975888
      w232435 (Computable.const 0) w486281 Computable.fst
    (w947723 Computable.fst (w004186 1)) (Computable.fst.comp Computable.snd) (Computable.snd.comp
        Computable.snd)

theorem w093778 :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => w252209 p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  Primrec.nat_max.to_comp.comp
    (w552764 w173063 w000141 w975888 w232435 w642776
        w486281 Computable.fst
      (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp
          Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)))
    (w379090.comp Computable.fst)

theorem w030796 : w244157 :=
  w640312 w154386 w000141 w975888 w232435
      w642776 w486281 (w353223) w173045 w045777
    w756813 w100439 w978477 w223864 w502564 w872048
        w316363 w199536 w142247 w919296 w182257
            w402018

theorem w578195 : w780551 :=
  w841985 w154386 w000141 w975888 w232435
      w642776
      w486281 w593964 (w353223) w173045
          w045777
    w756813 w100439 w978477 w223864 w502564 w872048
        w316363 w199536 w142247 w919296 w182257
            w402018
    w067723 w857019 w926717
        w892338
    w983507

theorem w478156 : w405231 :=
  w413840 w154386 w000141 w975888 w232435
      w642776 w486281 (w353223) w173045 w428890
    w756813 w100439 w978477 w223864 w502564 w872048
        w316363 w199536 w070808 w919296
            w182257 w402018
    w164605

theorem w554127 : w563053 :=
  w249814 w173063 w000141 w975888 w232435
      w642776 w486281 (w660335) w890890
    w689525 w756813 w100439 w978477 w223864 w502564
        w872048 w316363 w199536 w070808
            w919296 w182257
    w402018

theorem w600079 : w263690 :=
  ⟨fun p => w252209 p.1 p.2.1 p.2.2.1 p.2.2.2, w093778, w047371⟩

theorem w519460 : w153412 :=
  ⟨fun p => w662709 w401943 w029046 (w326984 w426207) (w004418 w029046)
      w112560 p.1 p.2.1 p.2.2, w250126, w679012⟩

theorem w867949 : w343276 :=
  ⟨fun p => w645805 (w662709 w401943 w029046 (w326984 w426207) (w004418
      w029046)
      w112560) p.1 p.2.1 p.2.2,
    w947723 (w529070 (C := w662709 w401943 w029046 (w326984 w426207) (w004418
        w029046) w112560) (w250126) Computable.fst
        (Computable.fst.comp Computable.snd)
        (w040872 (w947723 (Computable.snd.comp Computable.snd) (w004186 1)) (w947723 w721224 (w004186 1))))
      (w040872 (w040872 (w004186 2) Computable.fst) Computable.fst),
    w470474⟩

set_option maxHeartbeats 2000000 in
theorem w628492 {C_c : ℕ → ℕ → ℕ} (hP : w560610 C_c) (hc : Computable fun p : ℕ × ℕ => C_c p.1
    p.2) :
    w049802 := by
  have hA : Computable fun p : ℕ × ℕ × ℕ × ℕ => w252209 p.1 p.2.1 p.2.2.1 (2 * p.2.2.2 + 1) :=
    w104426 (C := w252209) w093778 Computable.fst
      (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp
          Computable.snd))
      (w947723 (w040872 (w004186 2) (Computable.snd.comp (Computable.snd.comp Computable.snd))) (w004186 1))
  have hB : Computable fun p : ℕ × ℕ × ℕ × ℕ => 2 * (p.2.2.2 + 1) * C_c p.1 p.2.1 + 1 :=
    w947723 (w040872 (w040872 (w004186 2) (w947723 (Computable.snd.comp (Computable.snd.comp Computable.snd))
        (w004186 1)))
      (hc.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))) (w004186 1)
  have hM : Computable fun p : ℕ × ℕ × ℕ × ℕ =>
      max (w252209 p.1 p.2.1 p.2.2.1 (2 * p.2.2.2 + 1)) (2 * (p.2.2.2 + 1) * C_c p.1 p.2.1 + 1)
          :=
    Primrec.nat_max.to_comp.comp hA hB
  have hM' : Computable fun p : ℕ × ℕ × ℕ × ℕ => w559087 w252209 C_c p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    hM.of_eq fun p => by unfold w559087; rfl
  exact ⟨_, hM', w999525 w047371 hP w930404 w899165
      w645750⟩

theorem w530610 : w049802 := w628492 w496516 w474045

end

end w403962.w560503
