import P.M28037
import P.M50855
import P.M24246
import P.M53354
import P.M87944
import P.M08437
import P.M94226
import P.M34374
import P.M91530
import P.M40834
import P.M06653
import P.M53598
import P.M18078
import P.M95090
import P.M46613
import P.M15491
import P.M46593
import P.M09997
import P.M25999
import P.M52338
import P.M12161
import P.M34723
import P.M65969
import P.M75140
import P.M10687
import P.M48025
import P.M56673
import P.M58305
import P.M92714
import P.M02160
import P.M37532
import P.M01205
import P.M30863
import P.M53839
import P.M66176
import P.M05489
import P.M45404
import P.M38671
import P.M68649
import P.M99599
import P.M80061
import P.M91297

open w439130.V.w052580 w439130.w633140

namespace w439130.w691679

theorem w505422 : w771794 where
  monomial := w602943
  equations := w723870
  differentials := w633140.w505422.differentials
  parameters := w952156
  trdeg := w954213
  centre := w780309
  discrete := w245807
  w044104 := w952549 w330323 w633140.w505422.w073519 w106373
  dependent := w158726
  w553900 := w512156
  w345302 := w962980
  w361512 := w361512
  w341147 := w341147
  w904099 := w904099

theorem w652370 : w836271 where
  w824300 := w314470
  parts := w677532
  change := w221157
  w821576 := w381550
  partition := w213792
  implicit := w528929
  w130779 := w594454
  dual := w637473
  w561428 := w456184
  w448161 := w247021
  transport := w011478
  extend := w643677
  embed := w137354
  w379750 := w360751
  w454885 := w953029
  split := w846737
  residueField := w304355
  residue := w494228
  bounded := w011270
  w225687 := w545783
  scale := w422505
  w437219 := w144561
  w151989 := w168260
  w252018 := w780329
  transition := w773854
  w494150 := w828728
  overlap := w115970
  w825230 := w685623
  w329719 := w963676
  root := w607997
  w523123 := w700233
  wedge := w164831
  decompose := w992514
  w147919 := w799429
  w024736 := w587827
  w402511 := w993960
  w206838 := w371395
  w672541 := w537837

theorem w329719 : w754510 := (w333453 w505422 w652370).1

theorem w147919 : w265516 := (w333453 w505422 w652370).2.1

theorem w024736 : w101886 := (w333453 w505422 w652370).2.2.1

theorem w206838 : w012717 := (w333453 w505422 w652370).2.2.2.1

theorem w672541 : w750062 := (w333453 w505422 w652370).2.2.2.2

theorem w616819 (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (X : v827334 L K)
    (Δ : w546665 X) (n : ℕ) (hΔ : w466639 Δ n) (F : Type) [Field F] [NumberField F] [Algebra F L]
    (S : Finset (NumberField.FinitePlace F)) (h : IsDense X {y | w557769 Δ S y}) :
    ¬ ∃ (p m : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : _), w258338 Δ n m ω f :=
  have := (algebraMap L ℂ).charZero
  (w206838 L K X Δ n hΔ).1 ((w003102 L K X Δ n hΔ).1 F S h)

end w439130.w691679
