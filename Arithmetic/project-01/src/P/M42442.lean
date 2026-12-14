import P.M92160
import P.M33156
import P.M31553
import P.M56805
import P.M58026
import P.M26822
import P.M25120
import P.M75655
import P.M22613
import P.M44083
import P.M99448
import P.M99353
import P.M05848
import P.M36350
import P.M76214
import P.M34494
import P.M74125
import P.M51805
import P.M36050
import P.M09392
import P.M90050
import P.M70224
import P.M37839
import P.M27166
import P.M17116
import P.M25757
import P.M40937
import P.M22002
import P.M28860
import P.M13147
import P.M75503
import P.M51017
import P.M61840
import P.M85148
import P.M17860
import P.M64442

namespace w439130.v819083
open w439130.V w439130.V.v817492 w439130.V.w618655 w439130.v262029 w439130.v262029.w988133 w439130.w906888 w439130.w906888.w487073

structure w974597 : Prop where
  traces : w891367
  w793227 : w964330
  fields : w623282
  next : w301096
  w003109 : w681588
  initial : w343747
  step : w051854
  w977238 : w448298
  w464261 : w596160
  w208618 : w566677
  frames : w295280

structure w539462 : Prop where
  quot : w937335
  gradient : w328407
  w927919 : w038804
  field : w218147
  dual : w402879
  w982453 : w010373

open v274497 in
theorem w227055 (a : ℕ) : v274497.w203833 a (v538031 a 9) :=
  w691151 w638647 w620917 (w902056 (w197134 w796002) (w845338 w913053))
    (One.w624528 v748001.w953084 One.w985723 w091024 w892624 w035001) a _ _
    (w647303 (i := 7) w620917)
    (w234184 w951798 w620917 a _ _ (w647303 (i := 4) w620917)
      (w719377 (w233111.w031787 w620917) a w214750.v126221.w183948 w972680.w864393
        w972680.w723419 _ fun _ => le_rfl))
    (w996670
    ⟨w000807, w198555, w010710, w131253, w182511, w710782.w876460, w813009,
      w527522⟩ a _ fun _ => le_rfl)

theorem w199731 : v734797.v715517 :=
  v734797.w999472 v734797.w099570 v734797.w742928

theorem w356809 (t : w974597) : w864398 :=
  have s := w233111.w031787 w620917
  have rank := v734797.w866622 w199731
  t.frames w638647 w620917 v665907.w729029 s.height w988133.v633830.w557665 (t.w464261 w564828.v879065.w995768)
    t.w208618 w447110 fun a =>
    have w671104 := w364162 a _ _ (w647303 (i := 0) (j := 4) w620917)
    have w522146 := (w647303 (a := a) (i := 9) (j := 10) w620917).1
    t.w977238 w638647 t.initial w988133.v633830.w948056 a (v538031 a 9) w522146
      (t.step w638647 a _ w522146
        (t.fields w638647 (v734797.w604204 rank) (v645707.v734797.w637590 rank)
          (t.traces (w761258.w231085 w913053)) a _ _ (w647303 (i := 4) w620917)
          (t.w793227 w214750.v126221.w183948 a _ _ (w647303 (i := 3) w620917) (w447895 s a s.height 2)
            (w369167 s a 1) (w184066 s a) (w447895 s a s.inverse 2)
            (s.factor a _ _ (w647303 (i := 1) w620917) (w447895 s a s.root 0) (w447895 s a s.height 0)))
          (w853573 (w850248.w300746 w850248.w207820 w850248.w550607 w850248.w464224
            w850248.w850077) w850248.w207820 w850248.w122785 a _ _ (w647303 (i := 1) w620917)
            (w176881 v734797.w099570 v074912.w906852 a _ _ (w647303 (i := 0) w620917)))
          w671104.1 w671104.2)
        (w227055 a) (t.next w618655.v633830.v036057 a _ _ (w647303 (i := 0) w620917)))
      (t.w003109 a _ _ (w647303 (i := 2) w620917) (w447895 s a s.root 1) (w369167 s a 0))

theorem w207895 (t : w539462) (frames : w864398) : w105947 :=
  have s := w233111.w031787 w620917
  ⟨w451509.w518379 w850248.w130639 w850248.w122785 _
      (t.dual w638647 w620917 w874488.w716125 w874488.w184405 w993786 s.kernel
        s.parameters w813777 w443566 t.field t.quot frames),
    t.w927919 w638647 w620917 w710878 t.quot t.gradient
      (w229209 w199731) frames, t.w982453 w638647 t.quot frames⟩

end w439130.v819083
