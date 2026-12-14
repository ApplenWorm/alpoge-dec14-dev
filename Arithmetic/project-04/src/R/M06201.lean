import Mathlib
import R.M29553
import R.M91027
import R.M03579
import R.M28420
import R.M37445
import R.M42939
import R.M63390
import R.M04054
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace w947660

structure w424359 (T : w933046.{u}) {Y : Scheme.{u}} (g : Y ⟶ T.scheme) where
  w916324 : Scheme.{u}
  w137512 : Scheme.{u}
  w057773 : w916324 ⟶ T.scheme
  w011900 : w916324 ⟶ Spec (CommRingCat.of T.base)
  ideal : w916324.IdealSheafData
  mult : ℕ
  boundary : List w916324.IdealSheafData
  left : w137512 ⟶ w916324
  top : w137512 ⟶ Y
  w697370 : w057773 ≫ T.w011900 = w011900
  dim_le : w217395 w916324 ≤ T.dim
  isPullback : IsPullback left top w057773 g
  valid : (w933046.mk T.base w916324 w011900 ideal mult boundary).v225906

namespace w424359

variable {T : w933046.{u}} {Y : Scheme.{u}} {g : Y ⟶ T.scheme}

abbrev v171233 (S : w424359 T g) : w933046.{u} :=
  w933046.mk T.base S.w916324 S.w011900 S.ideal S.mult S.boundary

abbrev w401118 (S : w424359 T g) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (E : List S.w137512.IdealSheafData) :
    w933046.{u} :=
  (S.v171233.w375917 S.w137512 k' (S.top ≫ q) S.left).w430183 E

theorem w377838 (S : w424359 T g) (hT : T.v225906)
    (hg : w376980 T g) (A : S.w916324.IdealSheafData) (y : ↥S.w137512) :
    w900427 (A.comap S.left) y = w900427 A (S.left.base y) := by
  have w107972 :
      (w933046.mk T.base S.w916324 S.w011900 S.ideal T.mult S.boundary).v225906 :=
    { charZero := S.valid.charZero
      w921582 := S.valid.w921582
      w388907 := S.valid.w388907
      one_le_mult := hT.one_le_mult
      w004176 := S.valid.w004176
      smooth := S.valid.smooth
      w240350 := S.valid.w240350 }
  exact hg S.w916324 S.w057773 S.w011900 S.ideal S.boundary w107972 S.w697370
    S.w137512 S.left S.top S.isPullback A y

theorem w932052 (S : w424359 T g) (hT : T.v225906)
    (hg : w376980 T g) (A : S.w916324.IdealSheafData) (c : ℕ∞)
    (hA : ∀ x : ↥S.w916324, w900427 A x ≤ c) (y : ↥S.w137512) :
    w900427 (A.comap S.left) y ≤ c := by
  rw [S.w377838 hT hg A y]
  exact hA (S.left.base y)

theorem w752957 (S : w424359 T g) [AlgebraicGeometry.Flat g] :
    AlgebraicGeometry.Flat S.left :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) S.isPullback.flip ‹AlgebraicGeometry.Flat g›

end w424359

def w742683 (T : w933046.{u}) {Y : Scheme.{u}} (g : Y ⟶ T.scheme)
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) : Prop :=
  ∀ (S : w424359 T g) (E : List S.w137512.IdealSheafData),
    w933046.w189128 (List.map (fun D => D.comap S.left) S.boundary) E →
    (S.w401118 k' q E).v225906 →
      w610157 E (S.ideal.comap S.left)
        = (w610157 S.boundary S.ideal).comap S.left

def w967633 (F : w015599.{u}) (n : ℕ) (T : w933046.{u}) {Y : Scheme.{u}}
    (g : Y ⟶ T.scheme) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) : Prop :=
  ∀ (S : w424359 T g),
    (∀ x : ↥S.w916324, w900427 S.ideal x ≤ (S.mult : ℕ∞)) →
    ∀ (E : List S.w137512.IdealSheafData),
      w933046.w189128 (List.map (fun D => D.comap S.left) S.boundary) E →
      (S.w401118 k' q E).v225906 →
      w217395 S.w137512 ≤ n →
        w543961 S.left (F (S.w401118 k' q E)).tow129261 (F S.v171233).tow129261

def w662019 (τ : w863653.{u}) (T : w933046.{u}) {Y : Scheme.{u}}
    (g : Y ⟶ T.scheme) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) : Prop :=
  ∀ (S : w424359 T g),
    w067216.w006461 S.v171233 →
    ∀ (E : List S.w137512.IdealSheafData),
      w933046.w189128 (List.map (fun D => D.comap S.left) S.boundary) E →
      w067216.w006461 (S.w401118 k' q E) →
        w543961 S.left
          (w596037 τ (S.w401118 k' q E)).tow129261
          (w596037 τ S.v171233).tow129261

structure w723206 (τ : w863653.{u}) (F : w015599.{u}) (n : ℕ)
    (T : w933046.{u}) {Y : Scheme.{u}} (g : Y ⟶ T.scheme) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) : Prop where
  rule : w967633 F n T g k' q
  flat : AlgebraicGeometry.Flat g
  w382250 : w662019 τ T g k' q
  w924910 : w742683 T g k' q
  order : w376980 T g

end w947660

end
