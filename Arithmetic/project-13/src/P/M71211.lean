import P.M81933
import P.M59597
import P.M32267
import P.M63413
import P.M92762
import P.M16263
import P.M17998
import P.M46469
import P.M07078
import P.M17868
import P.M92969
import P.M15184
import P.M26164
import P.M21622

namespace w439130.w078010
open w439130.V w439130.V.v817492 w439130.V.w618655 w439130.v262029 w439130.v262029.w988133 w439130.w906888
  w439130.w906888.w487073
open w439130.v274497

structure w836271 : Prop where
  w630204 : w932107
  algebra : w044297
  wide : w442511
  w078492 : w814486
  input : w649736
  chain : w481553
  w113122 : w409890
  w824519 : v697191
  linear : w395001
  inverse : w693050
  w623496 : w668204
  w960936 : w608364
  normal : w397808
  w667821 : w929736
  w907641 : w994923
  w400053 : w934357
  w842031 : w120000
  plain : w266220
  kinds : w708456
  w734408 : w980005
  decomposition : v628191
  w758493 : w973124
  small : w889061
  step : w678471
  w691511 : w631774

theorem w785757 (s : w836271) : w771914 := by
  have leaf : ∀ {P}, w426908 P → P (v538031 0 1) := fun h => h 0 _ _ (w647303 (i := 0) w620917)
  have clear := v621234.w895729 w661399
  have span := v748001.w953084
  have den := w761258.w231085 w913053
  have lin := s.linear s.w824519
  exact s.small w638647 w620917 span (s.w113122 w275513 w355443)
    (s.w842031 span lin (s.w960936 span lin s.w623496) (s.normal span s.w824519 lin s.inverse)
      (s.w667821 span s.w824519 lin) s.w907641 _ (s.w400053 span w620917 fun a =>
        w084572 clear w846084.elim a _ _ (w647303 (i := 0) w620917)))
    (s.plain w951798)
    (s.w758493 w620917 w951798 den (leaf w627152.w252161) One.w167067
      (s.kinds (w197134 w796002) (w845338 w913053))
          (s.w734408 den) s.decomposition)
    (s.chain w638647 w620917 den w951798 (leaf w198555.2.2)
        (leaf w627152.w711094)
      (leaf w627152.w252161) (s.input span clear)
      (s.w078492 w638647 w620917 (w063347 w796002)
          (leaf w627152.w262877)
        (s.wide w638647 w620917 (leaf (w000807 w387118)))
        (s.algebra w661399 span (s.w630204 span))))

theorem w179407 (s : w836271) : w968224 :=
  have fibre := w233111.w031787 w620917
  s.w691511 w638647 w620917 (w310451 v633830.v036057)
    (fun d => w106224 d _ _ (w647303 (i := 2) w620917) (w447895 fibre d fibre.root 1)
      (w369167 fibre d 0))
    w324796 (s.step w638647 w620917 w720224
      (fun d => w842532 w509453 d _ _ (w647303 (i := 2) w620917)
          (w447895 fibre d fibre.height 1)
        (w369167 fibre d 0))
      w761599 w324796
      (w598832 ⟨w884220, w533763, w276496, w933670, v722476,
          w481565, w929141,
        w710782.w201008, w710782.w780524, w125961⟩) (w785757 s))

end w439130.w078010
