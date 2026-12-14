import P.M71473
import P.M63483
import P.M55419
import P.M99727
import P.M18412
import P.M34384
import P.M73299
import P.M74552
import P.M39912
import P.M00759
import P.M63370
import P.M54587
import P.M81841
import P.M61476
import P.M37245
import P.M51844
import P.M99238
import P.M88505
import P.M74112
import P.M24880
import P.M76762
import P.M86314
import P.M28392
import P.M66857
import P.M77097
import P.M88644
import P.M34354
import P.M93299
import P.M77909
import P.M88952
import P.M11716
import P.M81913
import P.M78758
import P.M65683
import P.M32701
import P.M65824
import P.M75601
import P.M11884
import P.M19858
import P.M55912
import P.M29860
import P.M99352
import P.M45215
import P.M62446
import P.M30103
import P.M25019
import P.M56805
import P.M30394
import P.M06292
import P.M85256
import P.M28399
import P.M67324
import P.M85002
import P.M06693
import P.M84654
import P.M55072
import P.M49928
import P.M41303

namespace w439130.v274497
open w439130.V w439130.V.v817492 w439130.V.w618655 w439130.v262029 w439130.v262029.w988133 w439130.w906888 w439130.w906888.w487073

structure w018983 : Prop where
  choice : w242641
  model : w055664
  gate : w550665
  w208618 : w455043

structure w056485 : Prop where
  congruence : w913689
  w454279 : w005691
  w483221 : w303314
  minor : w139955
  w683356 : w666764
  w235343 : w246992
  w426872 : w119661
  row : w034114
  w464261 : w903060
  symbols : w039410

structure w708439 : Prop where
  tangent : w116457
  w754461 : w446080
  next : w789465
  zero : w030649
  relation : w342763
  w215121 : w679797
  height : w111832
  mono : w096169
  step : w678471
  w691511 : w631774
  w483221 : w224391

theorem w996670 (s : w066070) (a : ℕ) : w855058 (v538031 a 7) (w517102 a) := by
  have up : ∀ i j, i < j → v155653 a (v538031 a i) (v538031 a j) := fun _ _ h => w647303 w620917 h
  have clear := v621234.w895729 w661399
  have root := w305945 a _ _ (up 0 1 (by norm_num))
  exact w414392 s w387118 w638647 (w063347 w796002)
    (w761258.w231085 w913053) w451509.w878301 v756704.w099184 w620917
    w501006 w627152.w252161 w627152.w262877 w627152.w385462
    w627152.w711094 w627152.w244359 w627152.w170295 w627152.w169941
    w400636
    (w822218 a _ _ (up 2 5 (by norm_num)) (w969231 a _ _ (up 1 2 (by norm_num)) root))
    (w486112 (w621926 w473688 w382300) a _ _ (up 3 6 (by norm_num))
      (w663700 a _ _ (up 1 3 (by norm_num)) root)
      (w701684 a _ _ (up 2 3 (by norm_num)) (w663700 a _ _ (up 1 2 (by norm_num)) root))
      (w874520 clear a _ _ (up 1 3 (by norm_num))
        (w627152.w498749 a _ _ (up 0 1 (by norm_num))))
      (w084572 clear w846084.elim a _ _ (up 0 3 (by norm_num))))

theorem w074226 (f : w066070) (s : w018983) (a : ℕ) : w203833 a (v538031 a 8) :=
  s.gate w638647 w620917 (s.choice (w197134 w796002) (w845338 w913053))
    (One.w624528 v748001.w953084 One.w985723 w091024 w892624 w035001) a _ _
    (w647303 (i := 7) w620917)
    (s.model w951798 w620917 a _ _ (w647303 (i := 4) w620917)
      (w719377 (w233111.w031787 w620917) a w214750.v126221.w183948 w972680.w864393
        w972680.w723419 _ fun _ => le_rfl))
    (w996670 f a _ fun _ => le_rfl)

open One w988133.v625783 in
theorem w598832 (s : w056485) : v625783 :=
  have split := w811615 w335155 w729455
  have roots := w746498 w211738 w602157 w439981 w383719 w514696 w376923 w333290
    w668267 w925022 w821585 w729455 split w298842
  have w454279 := s.w454279 w358695 split
  have w483221 := s.w483221 w358695 w454279 roots.1 roots.2 (s.congruence w729455 split w298842)
  s.symbols w358695 (s.w464261 w483221 (s.minor w454279) s.w683356 s.w426872 (s.row w483221 s.w235343))

theorem w412950.mono {r n C E C' E' : ℕ} (h : w412950 r n C E) (hC : C ≤ C') (hE : E ≤ E') :
    w412950 r n C' E' := fun k F _ _ _ _ _ hr x h₀ h₁ => by
  have low := (v033979.w539082 E' k).2.2.2.1 C E hE
  have high := (v033979.w539082 E' k).2.1 C C' hC
  have := h k F hr x h₀ h₁
  unfold v033979.v538031 w836812 at low high
  linarith

theorem w929018 (f : w066070) (g : w018983) (y : w056485) (s : w708439) :
    (∀ r n, w412950 r n (w236386 r n) (w497112 r n)) ∧ w104713 :=
  have fibre := w233111.w031787 w620917
  have main := s.w691511 w638647 (s.next v633830.v036057)
    (fun d => s.zero d _ _ (w647303 (i := 2) w620917) (w447895 fibre d fibre.root 1) (w369167 fibre d 0))
    s.height (s.step w638647 w620917 s.tangent
      (fun d => s.relation s.w754461 d _ _ (w647303 (i := 2) w620917) (w447895 fibre d fibre.height 1)
        (w369167 fibre d 0))
      s.w215121 s.height s.mono (w598832 y) (g.w208618 w638647 w620917 (w074226 f g)))
  ⟨main, fun r n => (main r n).mono (s.w483221 w620917 r n).1 (s.w483221 w620917 r n).2⟩

end w439130.v274497
