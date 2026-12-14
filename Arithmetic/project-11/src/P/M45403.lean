import P.M03094
import P.M00023
import P.M32548
import P.M63479
import P.M04058
import P.M88653
import P.M39411
import P.M37075
import P.M62708
import P.M55020
import P.M61756
import P.M03345
import P.M13981
import P.M17857
import P.M89823
import P.M17141
import P.M28710
import P.M62399
import P.M51828
import P.M06132
import P.M57222
import P.M14501
import P.M28820
import P.M06777
import P.M74668
import P.M73501
import P.M97179
import P.M85780
import P.M85506
import P.M57857
import P.M98781
import P.M02770
import P.M93423
import P.M89874
import P.M07320
import P.M50609
import P.M49411
import P.M80599
import P.M62358
import P.M46433
import P.M90637
import P.M27356
import P.M13302

namespace w403962.w179356.v298554
open w439130 w439130.V w439130.V.w618655

def w352827 (g : ℕ) : ℕ := w351061.w719260 6 ((g + 2) ^ 27)

theorem w683069 (h : ℕ) : Primrec (w351061.w719260 h) := by
  induction h with
  | zero => exact Primrec.id
  | succ h ih => exact v534810.w043436.comp (Primrec.const 2) ih

theorem w571240 : Computable w352827 :=
  ((w683069 6).comp (v534810.w043436.comp
    (Primrec.nat_add.comp Primrec.id (Primrec.const 2)) (Primrec.const 27))).to_comp

theorem w764538 : w820376.w552837.w096169 := by
  rintro σ ι ι' _ _ f x V G G' hG ⟨S, o, o', h₀, h₁, h₂⟩
  refine ⟨S, o, o', h₀, hG.trans h₁, fun C hC => ⟨fun q hq => (h₂ C hC).1 q fun a => ?_,
    fun h => (h₂ C hC).2 fun a l => h a (f l)⟩⟩
  obtain ⟨c, hc, hl⟩ := hq a
  exact ⟨c, hc, fun l => hl (f l)⟩

open w018697 in
theorem w519636 (w727006 : w450958) : w997902 :=
  ⟨w727006, w322274.v786994.w745143, w322274.v879065.w166436,
    w290609.w309067, w290609.w614548,
    w179356.w655405, w179356.w742789,
    w179356.w500408 w322274.v786994.w745143 w322274.v131027.w160900
      w179356.w446100,
    ⟨w688410, w417428, w495069, w889900, v034543, w511949,
      w205071, w050904, w083506, w299494, w419146, w796773,
      w431920, w424420⟩,
    w764538⟩

theorem w652370 : w836271 :=
  ⟨w668130, w444244, w842784, w999789, w488778, w768484, w871901,
    w182171, w901029, w103924, w441726, w352916, w214729,
    w914419, w478816, w753309, w555655, w116505,
    w903958, w155617⟩

theorem w850855 (w208618 : w820376.w552837.w885023) : w434520 :=
  w768484 w668130 (w488778 w444244
    (w842784 w322274.v786994.w745143) w764538 w999789 w208618)

theorem w106857 (w727006 : w450958) (w208618 : w820376.w552837.w885023) :
    w179356.w932337 w352827 :=
  w020073 (w519636 w727006) w652370 w208618

end w403962.w179356.v298554
