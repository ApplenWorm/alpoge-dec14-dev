import Mathlib
import R.M29553
import R.M91027
import R.M06201
import R.M37205
import R.M50169
import R.M03579
import R.M42939
import R.M81686
import R.M91048
import R.M04054
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace w947660

namespace w424359

variable {T : w933046.{u}} {Y : Scheme.{u}} {g : Y ⟶ T.scheme}

theorem w710013 (S : w424359 T g) [AlgebraicGeometry.Smooth g] :
    AlgebraicGeometry.Smooth S.left :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) S.isPullback.flip ‹AlgebraicGeometry.Smooth g›

theorem w441379 (S : w424359 T g) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (hq : g ≫ T.w011900 = q) :
    S.left ≫ S.w011900 = S.top ≫ q := by
  rw [← S.w697370, ← hq, ← Category.assoc, S.isPullback.w, Category.assoc]

theorem w146981 (w012606 : w565862.{u}) (S : w424359 T g)
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (E : List S.w137512.IdealSheafData)
    (hE : w933046.w189128 (List.map (fun D => D.comap S.left) S.boundary) E)
    (hV : (S.w401118 k' q E).v225906) :
    (S.v171233.w375917 S.w137512 k' (S.top ≫ q) S.left).v225906 :=
  w012606.w719421 (S.w401118 k' q E) hV
    ((S.v171233.w375917 S.w137512 k' (S.top ≫ q) S.left).boundary) hE.symm

theorem w791884 (S : w424359 T g) (hT : T.v225906)
    (hg : w376980 T g)
    (w472461 : ∀ x : ↥S.w916324, w900427 S.ideal x ≤ (S.mult : ℕ∞)) (y : ↥S.w137512) :
    w900427 (S.ideal.comap S.left) y ≤ (S.mult : ℕ∞) :=
  S.w932052 hT hg S.ideal _ w472461 y

end w424359

theorem w855012 (hG : w649854.{u}) (τ : w863653.{u}) (n : ℕ)
    (F w159262 : w015599.{u}) (hF : w398405 (fun d => d ≤ n) F w159262)
    (T : w933046.{u}) (hT : T.v225906) (hdim : T.dim ≤ n) {Y : Scheme.{u}}
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth g]
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (hq : g ≫ T.w011900 = q) :
    w723206 τ F n T g T.base q := by
  have w862395 : w376980 T g := w894126 T hT g
  refine ⟨?_, ?_, ?_, ?_, w862395⟩
  · intro S w472461 E hE hV w544281
    have : AlgebraicGeometry.Smooth S.left := w424359.w710013 S
    exact hF.w903435 S.v171233 S.valid (le_trans S.dim_le hdim) w472461 S.w137512
      (S.top ≫ q) S.left (w424359.w441379 S q hq) E hE hV w544281
      (fun y => w424359.w791884 S hT w862395 w472461 y)
  · exact inferInstance
  · intro S w295639 E hE w690994
    have : AlgebraicGeometry.Smooth S.left := w424359.w710013 S
    exact w144970 hG.w657666 τ S.v171233 w295639
      S.w137512 (S.top ≫ q) S.left (w424359.w441379 S q hq) E hE w690994
  · intro S E hE hV
    have : AlgebraicGeometry.Smooth S.left := w424359.w710013 S
    exact hG.w872222 S.v171233 S.valid S.w137512
      (S.top ≫ q) S.left (w424359.w441379 S q hq)
      (w424359.w146981 hG.w657666 S T.base q E hE hV)
      E hE hV

end w947660

end
