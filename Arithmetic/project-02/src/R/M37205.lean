import Mathlib
import R.M66304
import R.M97060
import R.M29553
import R.M91027
import R.M93611
import R.M53566
import R.M28420
import R.M42939
import R.M04777
import R.M01475
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace w947660

structure w649854 : Prop where
  w052762 : w735904.{u}
  w331507 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ Z : T.scheme.IdealSheafData,
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.w011900) →
      w537593 T.w011900 Z T.boundary →
    ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), w718279 π Z →
    ∀ (J : T.scheme.IdealSheafData) (c : ℕ),
      (∀ x : ↥T.scheme, x ∈ Z.support → w900427 J x = (c : ℕ∞)) →
    ∀ J' : X'.IdealSheafData,
      w642662 π Z ^ c * J' = J.comap π →
    ∀ C' : Set ↥X', w127129 C' (↑(w642662 π Z).support : Set ↥X') →
      ¬ C' ⊆ (↑J'.support : Set ↥X')
  w181561 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (I : T.scheme.IdealSheafData) (y : ↥(T.v288993 L f).scheme),
      w900427 (I.comap (pullback.fst T.w011900 (w719513 T.base L f))) y =
        w900427 I ((pullback.fst T.w011900 (w719513 T.base L f)).base y)
  w778748 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ Z : T.scheme.IdealSheafData,
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.w011900) →
      w537593 T.w011900 Z T.boundary →
    ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), w718279 π Z →
    ∀ (J : T.scheme.IdealSheafData) (c : ℕ),
      (∀ x : ↥T.scheme, x ∈ Z.support → w900427 J x = (c : ℕ∞)) →
    ∀ J' : X'.IdealSheafData,
      w642662 π Z ^ c * J' = J.comap π →
    ∀ x' : ↥X', x' ∈ (w642662 π Z).support → w900427 J' x' ≤ (c : ℕ∞)
  w524511 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L),
      (T.v288993 L f).v225906 →
    ∀ M N : T.scheme.IdealSheafData,
      w879862 T.boundary T.ideal M N →
      w879862 (T.v288993 L f).boundary (T.v288993 L f).ideal
        (M.comap (pullback.fst T.w011900 (w719513 T.base L f)))
        (N.comap (pullback.fst T.w011900 (w719513 T.base L f)))
  w396117 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.w011900 = q →
      (T.w140027 Y q h).v225906 →
    ∀ M N : T.scheme.IdealSheafData,
      w879862 T.boundary T.ideal M N →
      w879862 (T.w140027 Y q h).boundary (T.w140027 Y q h).ideal
        (M.comap h) (N.comap h)
  w580795 : ∀ (T : w933046.{u}), T.v225906 →
    ∃ M N : T.scheme.IdealSheafData, w879862 T.boundary T.ideal M N
  w290690 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ M N M' N' : T.scheme.IdealSheafData,
      w879862 T.boundary T.ideal M N →
      w879862 T.boundary T.ideal M' N' →
      M = M' ∧ N = N'
  w192978 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ Z : T.scheme.IdealSheafData,
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.w011900) →
      w537593 T.w011900 Z T.boundary →
    ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), w718279 π Z →
    ∀ D ∈ T.boundary,
    ∀ C' : Set ↥X', w127129 C' (↑(w138317 π Z D).support : Set ↥X') →
      ∃ (η' : ↥X') (C : Set ↥T.scheme),
        C' = closure {η'} ∧
        η' ∉ (w642662 π Z).support ∧
        w127129 C (↑D.support : Set ↥T.scheme) ∧
        ¬ C ⊆ (↑Z.support : Set ↥T.scheme) ∧
        C = closure {π.base η'}
  w657666 : w565862.{u}

end w947660

end
