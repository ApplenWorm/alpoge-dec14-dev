import P.M99597
import P.M51975
import P.M41312
import P.M94934
import P.M72944
import P.M14150
import P.M37779
import P.M93867
import P.M37572
import P.M69720
import P.M26400
import P.M62478
import P.M93182
import P.M19279
import P.M93868
import P.M12232
import P.M88289
import P.M87114
import P.M94778
import P.M73619
import P.M54177
import P.M27516
import P.M21706
import P.M17975
import P.M45646
import P.M11975
import P.M29113
import P.M45667
import P.M22709
import P.M99166
import P.M96052
import P.M18315
import P.M83011
import P.M80792
import P.M04364
import P.M02023
import P.M53038
import P.M33021
import P.M40311
import P.M88079
import P.M34399
import P.M59970
import P.M38814
import P.M31308
import P.M15129
import P.M89509
import P.M99845
import P.M43552
import P.M43046
import P.M52709
import P.M40121
import P.M31271
import P.M32147
import P.M42497
import P.M50812
import P.M93799
import P.M92155
import P.M50041
import P.M23597
import P.M02406
import P.M45540
import P.M14853
import P.M92829
import P.M74456
import P.M25399
import P.M29449
import P.M19986
import P.M42570
import P.M06045
import P.M94946
import P.M53157
import P.M95407
import P.M54922
import P.M42606
import P.M56166
import P.M41875
import P.M87411

namespace w439130.v447140.v804606
open w439130.E

def w994648 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := w761581 (w135238 (w893043 w858269 w949398) w854341)

def w400896 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := w298913 w994648

def w269778 (n R d t : ℕ) : ℕ :=
  max (w543805 w994648 w029046 (w326984 w426207) (w004418 w029046) (fun _ _ d => d) w112560 n R d t) (w494386 n)

theorem w183694 : w036075 :=
  w214592 w905132 w083629 w891132 w116947
  w040499 w798526 w819788

theorem w769608 : w135572 w854341 :=
  w024915 _ _ _ w090817
    (w431141 (w888756 w561006 w476106)
      w416247)
    (w999449 w659666 w961118 w238460) w775917 w449849 w476106

theorem w545633 : w440173 (w326984 w426207) :=
  w425562 w635485 w737791

theorem w632890 : w350318 w029046 := w142452 w635485

theorem w899728 : w382550 (w004418 w029046) := w218146 w632890

section

theorem w915674 : w950044 :=
  w088079 w183694 w451207 w811882 w040499

theorem w245728 : w065262 w994648 :=
  w642624 w041746 w054233 w530777 w657409 w157350
    w506782 w769608 (w915674) w284263

theorem w424311 : w155753 w400896 := w210885 _ (w245728)

theorem w910300 : w609771 (w543805 w400896 w029046 (w326984 w426207) (w004418 w029046) (fun _ _ d => d) w112560) :=
  w502117 (w424311) w173045 w045777 w756813 w632890 w545633 w223864 w502564 w872048 w316363 w899728 w142247 w919296 w182257
    w402018

theorem w333795 : w981469 := fun n R d t hn => ⟨_, w910300 n R d t hn⟩

theorem w114244 : w243343 (w071847 w400896 w029046 (w326984 w426207) (w004418 w029046) (fun _ _ d => d) w112560 w412438) :=
  w963973 (w424311) w173045 w045777 w756813 w632890 w545633 w223864 w502564 w872048 w316363 w899728 w142247 w919296 w182257
    w402018 w067723 w857019
    w926717 w892338 w983507

theorem w184901 : w835405 := fun n R d t hn => ⟨_, w114244 n R d t hn⟩

theorem w278292 : w824932 (w543805 w400896 w029046 (w326984 w426207) (w004418 w029046) (fun _ _ d => d) w112560) w754176 :=
  w090685 (w424311) w173045 w428890 w756813 w632890 w545633 w223864 w502564 w872048 w316363 w899728 w070808 w919296
    w182257 w402018 w164605

theorem w944488 : w546890 :=
  ⟨w754176, fun n R d t hn => ⟨_, w278292 n R d t hn⟩⟩

theorem w651677 : w748405 (w543805 w994648 w029046 (w326984 w426207) (w004418 w029046) (fun _ _ d => d) w112560) w494386 :=
  w898170 (w245728) w890890 w689525 w756813 w632890 w545633 w223864 w502564 w872048 w316363 w899728 w070808
    w919296 w182257 w402018

theorem w460336 : w054504 :=
  ⟨w494386, fun n R d t hn => ⟨_, w651677 n R d t hn⟩⟩

theorem w332888 : w790070 (w269778) :=
  w660306 (w245728) w890890 w689525 w756813 w632890 w545633 w223864 w502564 w872048 w316363 w899728 w070808
    w919296 w182257 w402018 w164605

theorem w730360 : w100287 := fun n R d t hn => ⟨_, w332888 n R d t hn⟩

theorem w779158 : w634511 (w662709 w994648 w029046 (w326984 w426207) (w004418 w029046) w112560) :=
  w426400 (w245728) w890890 w239715 w756813 w632890 w545633 w223864 w502564 w872048 w316363 w899728 w402018
    w017003

theorem w951148 : w788290 := fun n d t hn => ⟨_, w779158 n d t hn⟩

theorem w824832 : w518217 (w645805 (w662709 w994648 w029046 (w326984 w426207) (w004418 w029046) w112560)) :=
  w972596 (w779158) w797762 w021305 w650896
    w645750

theorem w918713 : w493421 := fun n d t hn => ⟨_, w824832 n d t hn⟩

theorem w928900 : w006829 (w559087 (w269778) w830894) :=
  w999525 (w332888) w496516 w930404 w899165 w645750

theorem w076848 : w875747 := fun n q d t hn => ⟨_, w928900 n q d t hn⟩

end

theorem w459390 : Computable w949398 := v798222.w175059 v798222.w391620 v798222.w179588

theorem w598442 : Computable (w893043 w858269 w949398) :=
  show Computable fun k => (w858269 (w949398 k) + 1) * (w949398 k + 1) from
    w040872 (w947723 (w439130.v447140.w536633.comp w459390) (w004186 1)) (w947723 w459390 (w004186 1))

theorem w721224 : Computable fun p : ℕ × ℕ × ℕ => p.1.choose 2 :=
  (v852821 (w040872 Computable.fst (v425271 Computable.fst (w004186 1))) (w004186 2)).of_eq
    fun p => (Nat.choose_two_right p.1).symm

theorem w000141 : Computable fun p : ℕ × ℕ × ℕ => w029046 p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ => 6 * ((p.1 + 1) ^ 2 * (p.2.2 + 1) ^ 2 * (p.2.1 ^ p.1 + p.2.2 + 2)) from
    w040872 (w004186 6) (w040872 (w040872 (v100079 (w947723 Computable.fst (w004186 1)) (w004186 2))
      (v100079 (w947723 (Computable.snd.comp Computable.snd) (w004186 1)) (w004186 2)))
      (w947723 (w947723 (v100079 (Computable.fst.comp Computable.snd) Computable.fst) (Computable.snd.comp Computable.snd))
        (w004186 2)))

theorem w975888 :
    Computable fun p : ℕ × ℕ × ℕ => w326984 w426207 p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ => 2 ^ p.1 * p.1 + p.1 ^ 2 + p.1 * (2 * p.2.2 * (p.2.2 + 1)) from
    w947723 (w947723 (w040872 (v100079 (w004186 2) Computable.fst) Computable.fst) (v100079 Computable.fst (w004186 2)))
      (w040872 Computable.fst (w040872 (w040872 (w004186 2) (Computable.snd.comp Computable.snd))
        (w947723 (Computable.snd.comp Computable.snd) (w004186 1))))

theorem w232435 : Computable fun p : ℕ × ℕ × ℕ => w004418 w029046 p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ =>
      p.1 * w029046 p.1 p.2.1 p.2.2 + 16 * (p.2.1 ^ p.1 + 1) * 2 ^ p.1 * (p.1 + 1) ^ 3 from
    w947723 (w040872 Computable.fst w000141)
      (w040872 (w040872 (w040872 (w004186 16) (w947723 (v100079 (Computable.fst.comp Computable.snd) Computable.fst) (w004186 1)))
        (v100079 (w004186 2) Computable.fst)) (v100079 (w947723 Computable.fst (w004186 1)) (w004186 3)))

theorem w474045 : Computable fun p : ℕ × ℕ => w830894 p.1 p.2 :=
  show Computable fun p : ℕ × ℕ => 2 * (p.1 + 1).factorial * p.2 ^ (p.1 + 2) from
    w040872 (w040872 (w004186 2) (w970657 (w947723 Computable.fst (w004186 1)))) (v100079 Computable.snd (w947723 Computable.fst (w004186 2)))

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

theorem w358630 :
    Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => w994648 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  w842471 _ w854341 w598442 w957811

theorem w270083 :
    Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => w400896 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  w947723 (w720483 (C := w994648) w358630 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (w947723 (w040872 (w004186 2) (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))
        (w004186 1))
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))
    (w040872 (w004186 2) (w947723 (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
      (w004186 1)))

theorem w780964 :
    Computable fun p : ℕ × ℕ × ℕ => w662709 w994648 w029046 (w326984 w426207) (w004418 w029046) w112560 p.1 p.2.1 p.2.2 :=
  w552764 (Cₛ := fun _ _ _ => 0) w358630 w000141 w975888 w232435 (Computable.const 0) w486281 Computable.fst
    (w947723 Computable.fst (w004186 1)) (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)

theorem w971703 :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => w269778 p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  Primrec.nat_max.to_comp.comp
    (w552764 w358630 w000141 w975888 w232435 w642776 w486281 Computable.fst
      (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)))
    (w379090.comp Computable.fst)


theorem w046199 : w244157 :=
  w640312 w270083 w000141 w975888 w232435 w642776 w486281 (w424311) w173045 w045777
    w756813 w632890 w545633 w223864 w502564 w872048 w316363 w899728 w142247 w919296 w182257 w402018

theorem w976847 : w780551 :=
  w841985 w270083 w000141 w975888 w232435 w642776 w486281 w593964 (w424311) w173045 w045777
    w756813 w632890 w545633 w223864 w502564 w872048 w316363 w899728 w142247 w919296 w182257 w402018
    w067723 w857019 w926717 w892338
    w983507

theorem w607979 : w405231 :=
  w413840 w270083 w000141 w975888 w232435 w642776 w486281 (w424311) w173045 w428890
    w756813 w632890 w545633 w223864 w502564 w872048 w316363 w899728 w070808 w919296 w182257 w402018
    w164605

theorem w365407 : w563053 :=
  w249814 w358630 w000141 w975888 w232435 w642776 w486281 (w245728) w890890
    w689525 w756813 w632890 w545633 w223864 w502564 w872048 w316363 w899728 w070808 w919296 w182257
    w402018

theorem w909083 : w263690 :=
  ⟨fun p => w269778 p.1 p.2.1 p.2.2.1 p.2.2.2, w971703, w332888⟩

theorem w998841 : w153412 :=
  ⟨fun p => w662709 w994648 w029046 (w326984 w426207) (w004418 w029046) w112560 p.1 p.2.1 p.2.2, w780964, w779158⟩

theorem w902373 : w343276 :=
  ⟨fun p => w645805 (w662709 w994648 w029046 (w326984 w426207) (w004418 w029046) w112560) p.1 p.2.1 p.2.2,
    w947723 (w529070 (C := w662709 w994648 w029046 (w326984 w426207) (w004418 w029046) w112560) (w780964) Computable.fst
        (Computable.fst.comp Computable.snd)
        (w040872 (w947723 (Computable.snd.comp Computable.snd) (w004186 1)) (w947723 w721224 (w004186 1))))
      (w040872 (w040872 (w004186 2) Computable.fst) Computable.fst),
    w824832⟩

set_option maxHeartbeats 2000000 in
theorem w628492 {C_c : ℕ → ℕ → ℕ} (hP : w560610 C_c) (hc : Computable fun p : ℕ × ℕ => C_c p.1 p.2) :
    w049802 := by
  have hA : Computable fun p : ℕ × ℕ × ℕ × ℕ => w269778 p.1 p.2.1 p.2.2.1 (2 * p.2.2.2 + 1) :=
    w104426 (C := w269778) w971703 Computable.fst
      (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (w947723 (w040872 (w004186 2) (Computable.snd.comp (Computable.snd.comp Computable.snd))) (w004186 1))
  have hB : Computable fun p : ℕ × ℕ × ℕ × ℕ => 2 * (p.2.2.2 + 1) * C_c p.1 p.2.1 + 1 :=
    w947723 (w040872 (w040872 (w004186 2) (w947723 (Computable.snd.comp (Computable.snd.comp Computable.snd)) (w004186 1)))
      (hc.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))) (w004186 1)
  have hM : Computable fun p : ℕ × ℕ × ℕ × ℕ =>
      max (w269778 p.1 p.2.1 p.2.2.1 (2 * p.2.2.2 + 1)) (2 * (p.2.2.2 + 1) * C_c p.1 p.2.1 + 1) :=
    Primrec.nat_max.to_comp.comp hA hB
  have hM' : Computable fun p : ℕ × ℕ × ℕ × ℕ => w559087 w269778 C_c p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    hM.of_eq fun p => by unfold w559087; rfl
  exact ⟨_, hM', w999525 w332888 hP w930404 w899165 w645750⟩

theorem w284492 : w049802 := w628492 w496516 w474045

end

end w439130.v447140.v804606
