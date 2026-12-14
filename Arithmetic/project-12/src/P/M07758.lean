import P.M09985
import P.M06321
import P.M12838
import P.M80944
import P.M15761
import P.M38154
import P.M96091
import P.M10986
import P.M75823
import P.M72018
import P.M36892
import P.M37440
import P.M01137
import P.M46968
import P.M69204
import P.M08376
import P.M45408
import P.M00821
import P.M93693
import P.M50023
import P.M63899
import P.M62932
import P.M37825
import P.M27361
import P.M24884
import P.M93768
import P.M16038
import P.M75425
import P.M76781
import P.M58456
import P.M70357
import P.M21678
import P.M87620
import P.M20444
import P.M27133
import P.M66724
import P.M46528
import P.M51787
import P.M08197
import P.M40088
import P.M43740
import P.M99644
import P.M54383
import P.M53427
import P.M74973
import P.M99343
import P.M29753
import P.M82716
import P.M41015
import P.M78037
import P.M99074
import P.M83817
import P.M44014
import P.M80847
import P.M72043
import P.M63348
import P.M88527
import P.M62155
import P.M51276
import P.M23254
import P.M35371
import P.M93570
import P.M83386
import P.M08175
import P.M00598
import P.M39827
import P.M54612
import P.M20191
import P.M32673
import P.M95401
import P.M66468
import P.M03057
import P.M42138
import P.M56312
import P.M82941
import P.M76983
import P.M70719
import P.M42853
import P.M32202
import P.M87121
import P.M88725
import P.M40709
import P.M67929
import P.M17826
import P.M78689
import P.M13148
import P.M71748
import P.M75578
import P.M21850
import P.M62575
import P.M95541
import P.M22240
import P.M30712
import P.M85317
import P.M72615
import P.M61462

namespace w439130.v817492

section w897473
open Polynomial w387988 w439130.w057554

theorem w974215 (h : w897473.w500844) : w113691 := by
  intro k K _ _ _ _ f t y hf hd ⟨h1, h2, h3, h4⟩
  have hn : (X ^ 2 - C f : k[X][X]).natDegree = 2 := natDegree_X_pow_sub_C
  exact (h k K f t y hf hd ⟨h1, h2, by simp [h3], by omega, by rw [hn, h4]⟩).2

theorem w213923 : w040873 :=
  have h := w897473.w562601 w897473.w165410 w897473.v394382 (w897473.w836144 w897473.v394382)
  w932223 h.2 (w974215 h.1)

theorem w961102 : w874488 := w135757 w710159 w320064 w643677

theorem w869396 : w807461 := w063265 w961102 w116734 w528393 w247296

theorem w901346 : w786986 := w120138 w961102 w116734 w528393 w247296
end w897473

section w559789
open w439130.w559789

theorem v807956 : Loc :=
  have a : w851393 := ⟨w624800, w042869, w265259 w042869, w674163⟩
  have s := w532855 a
  ⟨a, s, w066998 a s, w902381 a s, w637542 a s (w902381 a s), w658012 a s⟩

theorem w672876 : w176095 :=
  ⟨v807956, w462490 v807956, w187349 v807956, w665436 v807956, w104608 v807956,
    w575437 v807956.2.1 (w462490 v807956) (w187349 v807956) (w665436 v807956) (w104608 v807956),
    w092160, w814078, w881148, w869680⟩

theorem w601307 : w200138 :=
  w278134 (w846919 w672876) (w938968 w672876 (w335994 v807956)) (w041813 w672876)
    (w249786 w672876) (w339646 w672876 w395085) (w768261 w672876 w395085)

theorem w316019 : w216952 :=
  w316286 (w240650 (w469703.w279672 w469703.w236493) w234427 w672876)
end w559789

section w376741
open w439130.w376741

theorem w534674 : w784141 ∧ v039129 :=
  have r := w175995
  have c := w710202 r
  have t := w066998 r c
  have e := w290845 t (w347808 r c t) (w151927 r c t) w092160 w814078 w869680
  ⟨w846919 c t w092160 w814078 w869680 e (w303923 r c t) (w999448 r c t)
      (w177901 r c t) (w219236 r c t),
    w802616 c w092160 w814078 w869680 e (w034741 r c t) w639873 (w535863 r c t)⟩
end w376741

open w439130.w057554 w439130.w208215 in
theorem w204912 : w691468 :=
  have c := w376741.w710202 w376741.w175995
  w422250 w213923
    (w497237 w469703.w236493 (w201714 w903544) w247296 w869396 w901346
      (w067116 w750620 w526362 w559789.w223344))
    w376741.w105876 w376741.w228319
    (w687539 w376741.w175995 c (w376741.w066998 w376741.w175995 c) w376741.w105876 w534674.1
      w534674.2 w750620 w696963 w246116 w521370 w219236 w908850 w936611
      w580048 w199785 w020556 w910509)

open w439130.w057554 w439130.w165290 in
theorem w171888 : w598138 :=
  w444206 w213923 w316019
    (w685646 w469703.w236493 (w201714 w903544) w247296 w869396 w901346
      (w488572 w526362 w559789.w223344 w559789.w823902))
    (w465234 w559789.w907515 w610319 w672876 w601307 (w422528 w672876 w601307) w440416
      (w868370 w818691 w624849 w389668 w440416))
    w559789.w451509.w955548 w204912

end w439130.v817492
