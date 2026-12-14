module

public import P.M35792
public import P.M42804

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803

open w903466
namespace v232698
variable {R : w913560} (S : v232698 R)
@[reducible] def v319415 : w678855 R where
  X := S.X
  w497732 g x y := Subtype.ext (S.w835216 g x.1 y.1)
  w953400 g t x := Subtype.ext (S.w916420 g t x.1)
  w446982 g x y := S.w916630 g x.1 y.1
  D := S.D
  w285291 := S.w285291
  w179796 := S.w179796
  w071747 := S.w071747
  w518340 := S.w518340
  bdd := S.v832321
  clip := S.v311397
  w190437 a x := S.w396231 a x.1 x.2
  w092833 := S.w092833
  w445673 := S.w445673
  w477780 := S.w477780
  bdd_smul _ t _ h := w083006.smul h t
  κ := S.κ
  w664480 := S.w664480
  K := S.K
  w147854 := S.w147854
  w273594 := S.w273594
  w802798 := S.w802798
  w098475 := S.w098475
  w941383 := S.w941383
  w273746 := S.w273746
  B 𝔭 := (S.v485645 𝔭).B
  ν 𝔭 := (S.v485645 𝔭).ν
  w427330 𝔭 := (S.v485645 𝔭).w427330
  w628312 _ g x h := (S.w727006 h).w628312 g x
  w623901 _ x y h := (S.w727006 h).w623901 x y
  w791263 _ x h := (S.w727006 h).w791263 x
  w144505 _ x h := (S.w727006 h).w144505 x
  w462505 _ x h := (S.w727006 h).w462505 x
  w110835 _ t x p h := (S.w727006 h).w110835 t x p
  w588041 _ g x p h := (S.w727006 h).w588041 g x p
  w200129 _ x y p q h := (S.w727006 h).w200129 x y p q
  w908617 _ x z h := (S.w727006 h).w908617 x z
  w534185 _ x p h := (S.w727006 h).w534185 x p
  col := S.w681517
  w093220 := S.w093220
end v232698

end w357961.w075803
