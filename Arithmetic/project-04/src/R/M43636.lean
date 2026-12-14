import Mathlib
import R.M73586
import R.M98547
import R.M40120
import R.M82921
import R.M97060
import R.M93428
import R.M88821
import R.M01475
import R.M19847
import R.M75610
import R.M31313
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

private theorem w552878 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {w864074 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType w864074] (S : w322038 k Y w864074) :
    S.w765566 := by
  intro i hi
  exact S.w047417.w164846 i hi

private theorem w653828 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {w864074 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType w864074] (S : w322038 k Y w864074) :
    ∀ i, i ≤ S.v725453 → AlgebraicGeometry.Smooth (S.w065347 i) := by
  intro i
  induction i with
  | zero =>
      intro _
      have : AlgebraicGeometry.Smooth S.w398194 := S.w051698
      rw [w322038.w154857, w129261.w019596]
      infer_instance
  | succ n ih =>
      intro hn
      have hlt : n < S.v725453 := hn
      have w332802 : AlgebraicGeometry.Smooth (S.w481659.w011900 n ≫ S.w398194) :=
        ih (Nat.le_of_lt hlt)
      have w459613 : w537593 (S.w481659.w011900 n ≫ S.w398194) (S.w481659.center n)
          (S.w047417.boundary n) := S.w047417.w164846 n hlt
      have hb : w718279 (S.w481659.w058096 n) (S.w481659.center n) :=
        S.w481659.w836267 n hlt
      have hres := w335140 w459613 hb
      rw [w322038.w154857, w129261.w877406, Category.assoc]
      exact hres

private theorem w620572 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {w864074 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType w864074] (S : w322038 k Y w864074) :
    S.w997968 := by
  intro i
  induction i with
  | zero =>
      intro _
      have : AlgebraicGeometry.Smooth (S.w065347 0) :=
        w653828 S 0 (Nat.zero_le _)
      have h0 : S.v064836 0 = ([] : List (S.v538031 0).IdealSheafData) := by
        rw [w322038.w698805, w165114.boundary_zero]
        rfl
      rw [h0]
      exact w215506 (S.w065347 0)
  | succ n ih =>
      intro hn
      have hlt : n < S.v725453 := hn
      have : AlgebraicGeometry.IsNoetherian (S.v538031 (n + 1)) :=
        w329299 S (n + 1) hn
      have : TopologicalSpace.NoetherianSpace ↥(S.v538031 (n + 1)) := inferInstance
      have hE : w059955 (S.w481659.w011900 n ≫ S.w398194)
          (S.w047417.boundary n) := ih (Nat.le_of_lt hlt)
      have w459613 : w537593 (S.w481659.w011900 n ≫ S.w398194) (S.w481659.center n)
          (S.w047417.boundary n) := S.w047417.w164846 n hlt
      have hb : w718279 (S.w481659.w058096 n) (S.w481659.center n) :=
        S.w481659.w836267 n hlt
      have hres := w183168
        (S.w481659.w011900 n ≫ S.w398194) (S.w481659.w058096 n)
        (S.w481659.center n) (S.w047417.boundary n) hb hE w459613
      rw [w322038.w154857, w129261.w877406, Category.assoc,
        w322038.w698805, S.w047417.w014886 n hlt]
      exact hres

theorem w550495 (A : w940945.{u}) (w246726 : w975425.{u})
    (w937731 : w544082.{u}) (w387345 : w650846.{u}) :
    w871517 A w246726 w937731 w387345 := by
  intro k _ _ Y w864074 _ _ _ _
  exact w552878 (w322038.w657387 A w246726 w937731 w387345 k Y w864074)

theorem w146634 (A : w940945.{u}) (w246726 : w975425.{u})
    (w937731 : w544082.{u}) (w387345 : w650846.{u}) :
    w426672 A w246726 w937731 w387345 := by
  intro k _ _ Y w864074 _ _ _ _
  exact w653828 (w322038.w657387 A w246726 w937731 w387345 k Y w864074)

theorem w215934 (A : w940945.{u}) (w246726 : w975425.{u})
    (w937731 : w544082.{u}) (w387345 : w650846.{u}) :
    w804683 A w246726 w937731 w387345 := by
  intro k _ _ Y w864074 _ _ _ _
  exact w620572 (w322038.w657387 A w246726 w937731 w387345 k Y w864074)

end w947660

end
