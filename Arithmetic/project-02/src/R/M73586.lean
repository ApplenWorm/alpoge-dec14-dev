import Mathlib
import R.M59081
import R.M98547
import R.M08729
import R.M88821
import R.M62299
import R.M01475
import R.M31313
import R.M80076
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace w947660

theorem w811734 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsNoetherian Y] [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] :
    AlgebraicGeometry.IsNoetherian X := by
  have : AlgebraicGeometry.IsLocallyNoetherian X :=
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace ↥X := AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace f
  constructor

theorem w458587 {X Y : Scheme.{u}} (e : X ≅ Y)
    [AlgebraicGeometry.IsNoetherian X] :
    AlgebraicGeometry.IsNoetherian Y := by
  have : AlgebraicGeometry.LocallyOfFiniteType e.inv := inferInstance
  have : AlgebraicGeometry.QuasiCompact e.inv := inferInstance
  exact w811734 e.inv

theorem w090975 {X X' : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
    {π : X' ⟶ X} {I : X.IdealSheafData} (h : w718279 π I) :
    AlgebraicGeometry.IsNoetherian X' := by
  have : AlgebraicGeometry.IsProper π := w970243.{u} X X' π I h
  have : AlgebraicGeometry.LocallyOfFiniteType π := inferInstance
  have : AlgebraicGeometry.QuasiCompact π := inferInstance
  exact w811734 π

theorem w718279.v980632 {X X' : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
    {π : X' ⟶ X} {I : X.IdealSheafData} (h : w718279 π I) :
    AlgebraicGeometry.IsNoetherian X' :=
  w090975 h

instance w891698 (k : Type u) [Field k] (n : Type u) [Finite n] :
    AlgebraicGeometry.IsNoetherian (w776099 k n) := by
  have : IsNoetherianRing ↑(CommRingCat.of (MvPolynomial n k)) :=
    inferInstanceAs (IsNoetherianRing (MvPolynomial n k))
  have : AlgebraicGeometry.IsNoetherian
      (Spec (CommRingCat.of (MvPolynomial n k))) := inferInstance
  exact w458587
    (AlgebraicGeometry.AffineSpace.SpecIso n (CommRingCat.of k)).symm

theorem w972076 {X : Scheme.{u}} (B : w129261 X)
    [AlgebraicGeometry.IsNoetherian X] (i : ℕ) (hi : i ≤ B.length) :
    AlgebraicGeometry.IsNoetherian (B.v482225 i) := by
  revert hi
  induction i with
  | zero =>
    intro _
    exact w458587 B.isoZero.symm
  | succ n ih =>
    intro hi
    have hn : n < B.length := hi
    exact @w090975 (B.v482225 n) (B.v482225 (n + 1)) (ih (le_of_lt hn)) _ _
      (B.w836267 n hn)

instance w129261.w361547 {X : Scheme.{u}} (B : w129261 X)
    [AlgebraicGeometry.IsNoetherian X] : AlgebraicGeometry.IsNoetherian B.top :=
  w972076 B B.length le_rfl

theorem w329299 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {w864074 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType w864074] (S : w322038 k Y w864074) (i : ℕ)
    (hi : i ≤ S.v725453) :
    AlgebraicGeometry.IsNoetherian (S.v538031 i) := by
  revert hi
  induction i with
  | zero =>
    intro _
    have : AlgebraicGeometry.IsNoetherian S.w210473 :=
      w891698 k (ULift.{u, 0} (Fin S.dim))
    exact w458587 S.w481659.isoZero.symm
  | succ n ih =>
    intro hi
    have hn : n < S.v725453 := hi
    exact @w090975 (S.v538031 n) (S.v538031 (n + 1)) (ih (le_of_lt hn)) _ _
      (S.w481659.w836267 n hn)

theorem w249406 (A : w940945.{u}) (w246726 : w975425.{u})
    (w937731 : w544082.{u}) (w387345 : w650846.{u}) :
    w087793 A w246726 w937731 w387345 := by
  intro k _ _ Y w864074 _ _ _ _ i hi
  exact w329299 (w322038.w657387 A w246726 w937731 w387345 k Y w864074) i hi

end w947660
