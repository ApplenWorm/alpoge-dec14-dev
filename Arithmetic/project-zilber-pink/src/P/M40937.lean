import P.M54382
import P.M09459
import P.M92373

namespace w439130.V.v817492
open w439130.V.w618655

structure w534413 : Prop where
  w727006 : w575420
  height : w426908 w332159
  root : w426908 w805659.w210951
  kernel : w426908 w606052
  inverse : w426908 w481856
  parameters : w422351
  factor : w770590
  generator : w221525
  model : w454173

structure w617180 : Prop where
  linear : v734797.w504890
  relation : v734797.w790259
  zeros : v734797.w312813
  rank : v734797.w338804
  small : v734797.w324656
  transfer : v734797.w276543
  degree : w287755
  witness : w530017
  w671104 : w790324
  traces : w864192
  w793227 : w964330
  fields : w623282

structure w708439 : Prop where
  tangent : w426908 w747220
  next : w301096
  w003109 : w681588
  w977238 : w448298
  w464261 : w596160
  w208618 : w566677
  w849280 : w958737
  frames : w639399
  w982453 : w325988

variable (s : w534413) (a : ℕ)
include s

theorem w447895 {P : (ℕ → ℕ) → Prop} (h : w426908 P) (j : ℕ) : P (v538031 a (j + 1)) :=
  h a _ _ (w647303 s.w727006 j.succ_pos)

theorem w369167 (j : ℕ) : w737740 a (v538031 a (j + 2)) :=
  s.parameters a _ _ (w647303 (i := 1) s.w727006 (by omega)) (w447895 s a s.kernel 0)

theorem w184066 : v717933 a (v538031 a 3) :=
  s.generator a _ _ (w647303 (i := 2) s.w727006) (w447895 s a s.height 1) (w369167 s a 0)
    (s.factor a _ _ (w647303 (i := 1) s.w727006) (w447895 s a s.root 0) (w447895 s a s.height 0))

theorem w719377 (lift : w214750.v126221.w030355) (free : w972680.w556898)
    (covers : w972680.w123252) : w855058 (v538031 a 4) (w878190 a) := fun _ h =>
  s.model lift free covers a _ _ (w818837 s.w727006 h) (w447895 s a s.height 2) (w369167 s a 1)
    (w184066 s a) (w447895 s a s.inverse 2)

theorem w765642 (t : w617180) (lift : w214750.v126221.w030355) (minpoly : v074912.w234781)
    (place : w850248.w791401) (w543663 : w850248.w248227) (ext : w850248.w469660) :
    w842788 a (v538031 a 9) fun g => 2 ^ v538031 a 9 g :=
  have rank := t.rank (t.zeros t.linear t.relation)
  have w671104 := t.w671104 a _ _ (w647303 (i := 0) (j := 4) s.w727006)
  t.fields (t.transfer rank) (t.small rank) t.traces a _ _ (w647303 (i := 4) s.w727006)
    (t.w793227 lift a _ _ (w647303 (i := 3) s.w727006) (w447895 s a s.height 2) (w369167 s a 1)
      (w184066 s a) (w447895 s a s.inverse 2))
    (t.witness place w543663 ext a _ _ (w647303 (i := 1) s.w727006)
      (t.degree t.linear minpoly a _ _ (w647303 (i := 0) s.w727006))) w671104.1 w671104.2

theorem w071508 (u : w708439) (cut : v633830.v468098) (w473136 : w564828.v786994.w416564)
    (rankOne : w564828.v879065.w623690) (le : v665907.w472291) (gate : ∀ a, w203833 a (v538031 a 9))
    (normal : ∀ a, w842788 a (v538031 a 9) fun g => 2 ^ v538031 a 9 g) : w724852 ∧ w983870 :=
  have frames := u.frames s.w727006 le s.height u.tangent (u.w464261 w473136 rankOne) u.w208618 u.w849280 fun a =>
    u.w977238 a (v538031 a 9) (w647303 (j := 10) s.w727006).1 (normal a) (gate a)
      (u.next cut a _ _ (w647303 (i := 0) s.w727006))
      (u.w003109 a _ _ (w647303 (i := 2) s.w727006) (w447895 s a s.root 1) (w369167 s a 0))
  ⟨frames, u.w982453 frames⟩

end w439130.V.v817492
