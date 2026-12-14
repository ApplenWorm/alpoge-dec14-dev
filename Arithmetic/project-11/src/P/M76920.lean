import P.M41854
import P.M47634
import P.M41202
import P.M23269
import P.M36443
import P.M09632
import P.M50657
import P.M58567
import P.M64306
import P.M41150
import P.M04926
import P.M15351
import P.M79783
import P.M53185
import P.M67616
import P.M06117
import P.M48006
import P.M70567

section

namespace w403962.w179356.v298554
open w439130 w439130.V w439130.V.w704960 w439130.v262029.w451509.v502029 w179356.w915357

theorem w528772 (k : w997902) (count : w915357.w765722 w663581) :
    w756217 := by
  have core := w915357.w652100 _ w290609.v555161.w419242
      (w915357.w489141 w915357.w487323 _ k.discriminant k.generated count)
  have h : w848634 w792482 := fun d g m hm =>
    v534810.w431476 (core d g m hm) subset_rfl
        (w179356.w024301 (w642273.1 d g) (Nat.cast_nonneg m) _)
  exact ⟨h, w915357.w232261 _ h, w915357.w643942 _
      (w915357.w232261 _ h),
    w915357.w421085 _ (w290609.v555161.w272153
        w290609.v555161.w311912 w290609.v555161.w339336) h,
            fun d l g hl K _ _ hK =>
      (w915357.w864548 _ (w915357.w927335 _
          w290609.v555161.w629956 w290609.v555161.w075056 h) d
              l g hl K hK).trans
        (w179356.w024301 (w642273.2 d l g) (abs_nonneg _) _)⟩

theorem w093942 (k : w997902) (s : w836271) (w208618 : w820376.w552837.w885023) :
    w756217 :=
  have w152134 := s.w152134 k.w727006 k.short
      (s.frames s.cut (s.step s.w215121 (s.w464261 k.w473136) k.mono s.height w208618))
  have linear := s.linear k.w727006 (s.speed k.w727006 k.roots.dual k.roots.product k.roots.separation
    k.roots.vector (s.w407061 k.w727006 (k.roots.roots k.w727006)))
  w528772 k (w717686 k.w387973 linear
    (s.w199536 k.roots.w050328 k.roots.w117464 k.roots.split
    (s.integral k.w683356 k.radical k.roots.w050328 k.roots.strict))
        (s.count s.avoid s.cells (s.cluster k.w727006 w152134 s.w901029)))

end w403962.w179356.v298554
