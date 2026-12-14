import Mathlib
import R.M29553
import R.M16510
import R.M91027
import R.M37445
import R.M42939
import R.M63390
import R.M81686
import R.M04086
import R.M91048
import R.M85715
import R.M01475
import R.M04054
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace w947660

def w625162 : Prop :=
  ∀ (T : w933046.{u}), T.v225906 →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.w011900 = pB →
      ∀ (w378386 : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@w933046.mk T.base T.instField B pB w378386 T.mult EB).v225906 →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B)
          (b' : Q ⟶ pullback T.w011900 (w719513 T.base L f)),
          IsPullback a b' b (pullback.fst T.w011900 (w719513 T.base L f)) →
          ∀ (A : B.IdealSheafData) (y : ↥Q), w900427 (A.comap a) y = w900427 A (a y)

instance w639874 (k L : Type u) [Field k] [Field L]
    (f : k →+* L) (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) :
    AlgebraicGeometry.Surjective (pullback.fst p (w719513 k L f)) :=
  inferInstance

private theorem w180713 (w012606 : w565862.{u})
    (hinv : w863653.{u})
    (w472461 : w625162.{u}) (T : w933046.{u})
    (hT : w067216.w006461 T) (L : Type u) [Field L] [CharZero L]
    (f : T.base →+* L) (E' : List (T.v288993 L f).scheme.IdealSheafData)
    (hE : w933046.w189128 (T.v288993 L f).boundary E')
    (hT' : w067216.w006461 ((T.v288993 L f).w430183 E')) :
    w543961 (pullback.fst T.w011900 (w719513 T.base L f))
      (w596037 hinv ((T.v288993 L f).w430183 E')).tow129261
      (w596037 hinv T).tow129261 := by
  have : AlgebraicGeometry.Flat (pullback.fst T.w011900 (w719513 T.base L f)) :=
    inferInstance
  have w955860 : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.w011900 = pB →
      ∀ (w378386 : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@w933046.mk T.base T.instField B pB w378386 T.mult EB).v225906 →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B)
          (b' : Q ⟶ pullback T.w011900 (w719513 T.base L f)),
          IsPullback a b' b (pullback.fst T.w011900 (w719513 T.base L f)) →
          ∀ (A : B.IdealSheafData) (z : ↥Q), w900427 (A.comap a) z = w900427 A (a z) :=
    w472461 T hT.valid L f
  exact w027423 w012606 hinv T
    (pullback T.w011900 (w719513 T.base L f)) L
    (pullback.snd T.w011900 (w719513 T.base L f))
    (pullback.fst T.w011900 (w719513 T.base L f)) E' hT hE.symm hT' w955860

theorem w213162
    (w012606 : w565862.{u}) (hinv : w863653.{u})
    (w472461 : w625162.{u}) (P : ℕ → Prop) :
    w067216.w459720 P (w596037 hinv) := by
  have w139471 := w555988 w012606 hinv
  have w713276 : ∀ T : w933046.{u}, w067216.w006461 T →
      ∀ i : ℕ, i < (w596037 hinv T).length →
        (w596037 hinv T).center i ≠ ⊤ := fun T hT i hi =>
    (Scheme.IdealSheafData.w618865 _).mp
      (w151934 w012606 hinv T hT i hi)
  refine
    { w752403 := fun T hT _ => w139471.w752403 T hT
      cert := fun T hT _ => w139471.cert T hT
      base_change := ?_
      w921036 := ?_
      center_eq := fun T hT _ => w139471.center_eq T hT
      w341953 := fun T hT _ => w139471.w341953 T hT
      w114807 := fun T hT _ => w139471.w114807 T hT
      w867233 := fun T hT _ => w139471.w867233 T hT
      center_nonempty := fun T hT _ => w139471.center_nonempty T hT
      w127779 := fun T hT _ => w139471.w127779 T hT
      w903435 := ?_
      w534293 := ?_
      w695761 := fun T hT _ => w139471.w695761 T hT }
  · intro T hT _ L instL w604230 f E' hE hT' _
    exact w180713 w012606 hinv w472461 T hT L f E' hE hT'
  · intro T hT _ L instL w604230 f E' hE hT' _
    exact (w180713 w012606 hinv w472461 T hT L f E' hE
      hT').w690804 (w713276 T hT)
  · intro T hT _ Y q h w378534 hq E' hE hT' _
    exact w144970 w012606 hinv T hT Y q h hq E' hE hT'
  · intro T hT _ Y q h w378534 w621334 hq E' hE hT' _
    exact (w144970 w012606 hinv T hT Y q h hq E' hE
      hT').w690804 (w713276 T hT)

end w947660
