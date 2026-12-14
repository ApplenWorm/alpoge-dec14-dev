import Mathlib
import R.M29553
import R.M55916
import R.M37205
import R.M01475
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace w947660

def w376980 (T : w933046.{u}) {Y : Scheme.{u}} (g : Y ⟶ T.scheme) : Prop :=
  ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base))
    (w378386 : B.IdealSheafData) (EB : List B.IdealSheafData),
    (w933046.mk T.base B pB w378386 T.mult EB).v225906 →
    b ≫ T.w011900 = pB →
    ∀ (Q : Scheme.{u}) (q : Q ⟶ B) (p : Q ⟶ Y), IsPullback q p b g →
    ∀ (A : B.IdealSheafData) (y : ↥Q),
      w900427 (A.comap q) y = w900427 A (q.base y)

theorem w894126 (T : w933046.{u}) (_hT : T.v225906)
    {Y : Scheme.{u}} (g : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth g] :
    w376980 T g := by
  intro B b pB w378386 EB hB hcomm Q q p hpb A y
  have : CharZero T.base := hB.charZero
  have : AlgebraicGeometry.Smooth pB := hB.smooth
  have : AlgebraicGeometry.Smooth q :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @AlgebraicGeometry.Smooth) hpb.flip inferInstance
  exact w682443 T.base pB q A y

theorem w257454 (hG : w649854.{u}) (T : w933046.{u})
    (_hT : T.v225906) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L) :
    w376980 T (pullback.fst T.w011900 (w719513 T.base L f)) := by
  intro B b pB w378386 EB hB hcomm Q q p hpb A y
  have w619423 : IsPullback q (p ≫ pullback.snd T.w011900 (w719513 T.base L f)) pB
      (w719513 T.base L f) := by
    rw [← hcomm]
    exact hpb.paste_vert (IsPullback.of_hasPullback T.w011900 (w719513 T.base L f))
  have he : w619423.isoPullback.hom ≫ pullback.fst pB (w719513 T.base L f) = q :=
    w619423.isoPullback_hom_fst
  have : IsOpenImmersion w619423.isoPullback.hom := inferInstance
  have w036682 := hG.w181561 (w933046.mk T.base B pB w378386 T.mult EB) hB L f A
      (w619423.isoPullback.hom.base y)
  have hq : (pullback.fst pB (w719513 T.base L f)).base (w619423.isoPullback.hom.base y)
      = q.base y := congrArg (fun m : Q ⟶ B => m.base y) he
  calc w900427 (A.comap q) y
      = w900427 (A.comap (w619423.isoPullback.hom ≫
          pullback.fst pB (w719513 T.base L f))) y := by
        rw [he]
    _ = w900427 ((A.comap (pullback.fst pB (w719513 T.base L f))).comap
          w619423.isoPullback.hom) y := by
        rw [Scheme.IdealSheafData.comap_comp]
    _ = w900427 (A.comap (pullback.fst pB (w719513 T.base L f)))
          (w619423.isoPullback.hom.base y) :=
        w602465 _ _ y
    _ = w900427 A ((pullback.fst pB (w719513 T.base L f)).base
          (w619423.isoPullback.hom.base y)) := w036682
    _ = w900427 A (q.base y) := by rw [hq]

end w947660

end
