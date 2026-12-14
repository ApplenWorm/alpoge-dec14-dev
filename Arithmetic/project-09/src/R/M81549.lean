import Mathlib
import R.M25534
import R.M29553
import R.M16510
import R.M91027
import R.M49707
import R.M87560
import R.M38837
import R.M37205
import R.M72912
import R.M68916
import R.M60115
import R.M28420
import R.M81764
import R.M04346
import R.M87899
import R.M85715
import R.M16094
import R.M01475
import R.M04054
import R.M47355
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w111996

private theorem w232767 (hG : w649854.{u}) :
    w625162.{u} := by
  intro T hT L _ _ f B b pB w386718 w378386 EB w703352 Q a b' hpb A y
  subst w386718
  have hQ : IsPullback
      (Limits.pullback.fst b (Limits.pullback.fst T.w011900 (w719513 T.base L f)))
      (Limits.pullback.snd b (Limits.pullback.fst T.w011900 (w719513 T.base L f))) b
      (Limits.pullback.fst T.w011900 (w719513 T.base L f)) :=
    IsPullback.of_hasPullback _ _
  let E : Q ≅ Limits.pullback (b ≫ T.w011900) (w719513 T.base L f) :=
    hpb.isoIsPullback B (Limits.pullback T.w011900 (w719513 T.base L f)) hQ ≪≫
      Limits.pullbackRightPullbackFstIso T.w011900 (w719513 T.base L f) b
  have he : E.hom ≫ Limits.pullback.fst (b ≫ T.w011900) (w719513 T.base L f) = a := by
    simp [E, Iso.trans_hom]
  have hcomp : A.comap a =
      (A.comap
        (Limits.pullback.fst (b ≫ T.w011900) (w719513 T.base L f))).comap E.hom := by
    rw [← he]
    simp [Scheme.IdealSheafData.comap_comp]
  have h1 : w900427 (A.comap a) y
      = w900427 (A.comap (Limits.pullback.fst (b ≫ T.w011900) (w719513 T.base L f)))
          (E.hom.base y) := by
    rw [hcomp]
    exact w947660.w962299 E.hom _ y
  have h2 := hG.w181561
    (w933046.mk T.base B (b ≫ T.w011900) w378386 T.mult EB) w703352 L f A (E.hom.base y)
  have h3 : w900427 A
      ((Limits.pullback.fst (b ≫ T.w011900) (w719513 T.base L f)).base (E.hom.base y))
      = w900427 A (a y) := by
    rw [← he]
    simp
  exact h1.trans (h2.trans h3)

theorem w487738 (hG : w649854.{u})
    (hinv : w863653.{u}) : w467152 hinv := by
  have h := w213162 hG.w657666 hinv
      (w232767 hG) (fun _ => True)
  exact
    { cert := fun T hTm i hi => h.cert T hTm trivial i hi
      center_nonempty := fun T hTm i hi => h.center_nonempty T hTm trivial i hi
      w127779 := fun T hTm => h.w127779 T hTm trivial
      w695761 := fun T hTm hc => h.w695761 T hTm trivial hc }

theorem w311402 (hG : w649854.{u}) (hinv : w863653.{u}) (n : ℕ)
    (A B : w015599.{u}) (hspec : w398405 (fun d => d ≤ n) A B) :
    w715467 (fun d => d ≤ n) (fun T => w541438 hinv T (w726988 T A)) A := by
  have w295639 : w467152 hinv := w487738 hG hinv
  refine
    { cert := fun T hT hdim i hi => w657651 hG hinv w295639 hspec hT hdim i hi
      w013738 := fun T hT hdim hE w472461 =>
        w435473 hG hinv w295639 hspec hT hdim hE w472461
      center_nonempty := fun T hT hdim i hi =>
        w212717 hG hinv w295639 hspec hT hdim i hi
      w127779 := fun T hT hdim => w290132 hG hinv w295639 hspec hT hdim
      w695761 := fun T hT hdim hc =>
        w161378 hinv T A hc
      base_change := ?_
      w921036 := ?_
      w903435 := ?_
      w534293 := ?_ }
  · intro T hT hdim L _ _ f E' hE hT' w005108
    exact w733700 hG hinv n A B hspec T hT hdim L
      (w006709 T L f) (w723772 T L f) E' hE.symm hT' w005108
      (w385136 hG hinv n A B hspec T hT hdim L f)
  · intro T hT hdim L _ _ f E' hE hT' w005108
    have hp := w733700 hG hinv n A B hspec T hT hdim L
      (w006709 T L f) (w723772 T L f) E' hE.symm hT' w005108
      (w385136 hG hinv n A B hspec T hT hdim L f)
    have hsurj : AlgebraicGeometry.Surjective (w723772 T L f) :=
      w639874 T.base L f T.scheme T.w011900
    exact hp.w690804 fun i hi =>
      (Scheme.IdealSheafData.w618865 _).mp
        (w212717 hG hinv w295639 hspec hT hdim i hi)
  · intro T hT hdim Y q h w387345 hq E' hE hT' w005108
    have := w387345
    exact w733700 hG hinv n A B hspec T hT hdim T.base q h E'
      hE.symm hT' w005108 (w855012 hG hinv n A B hspec T hT hdim h q hq)
  · intro T hT hdim Y q h w387345 hsurj hq E' hE hT' w005108
    have := w387345
    have := hsurj
    have hp := w733700 hG hinv n A B hspec T hT hdim T.base q h E'
      hE.symm hT' w005108 (w855012 hG hinv n A B hspec T hT hdim h q hq)
    exact hp.w690804 fun i hi =>
      (Scheme.IdealSheafData.w618865 _).mp
        (w212717 hG hinv w295639 hspec hT hdim i hi)

theorem w244959 (hG : w649854.{u})
    (hres : w818840.{u}) (n : ℕ) (A B : w015599.{u})
    (hspec : w398405 (fun d => d ≤ n) A B) :
    w715467 (fun d => d ≤ n) ((w605563 hres).w984016 A) A :=
  w311402 hG w137122 n A B hspec

end w111996

end w947660

end
