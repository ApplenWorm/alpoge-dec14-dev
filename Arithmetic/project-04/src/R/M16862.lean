import Mathlib
import R.M88821
import R.M22456
import R.M81735
import R.M20924
import R.M21731
import R.M39239
import R.M06499
import R.M20820
import R.M43824
import R.M18583
import R.M01475
import R.M20159
import R.M31313
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

theorem w545211 (w387345 : w650846.{u}) :
    w467790.{u} :=
  w971928 w387345 w718122

theorem w031868
    (A : w940945.{u})
    (hAlg : w969571 A) (hw : w676762 A)
    (w246726 : w975425.{u}) (w490711 : w544082.{u})
    (w387345 : w650846.{u}) (hex : w650310 A w246726 w490711 w387345)
    (hcmp : w429462.{u}) (hS : w467790.{u}) :
    w999828 (w085903 A w246726 w490711 w387345 hex) := by
  have h := w610215 (w315263 A hw)
    (w978374 w246726 w490711 w387345)
    (w340308 A hAlg hw w387345 hcmp)
    (w273935 A hAlg hw)
    (w521582 A hw) hS w387345 w409979
  rw [w207696,
    w052861 A hw w246726 w490711 w387345 hex] at h
  exact h

theorem w553136
    (A : w940945.{u})
    (hAlg : w969571 A) (hw : w676762 A)
    (w246726 : w975425.{u}) (w490711 : w544082.{u})
    (w387345 : w650846.{u}) (hex : w650310 A w246726 w490711 w387345)
    (hcmp : w429462.{u}) (hS : w467790.{u}) :
    w406678 (w085903 A w246726 w490711 w387345 hex) := by
  have h := w174157 (w315263 A hw)
    (w978374 w246726 w490711 w387345)
    (w340308 A hAlg hw w387345 hcmp)
    (w273935 A hAlg hw)
    (w521582 A hw) hS w387345 w409979
  rw [w207696,
    w052861 A hw w246726 w490711 w387345 hex] at h
  exact h

theorem w584498 (A : w940945.{u})
    (hAlg : w969571 A) (hw : w676762 A)
    (w246726 : w975425.{u}) (w490711 : w544082.{u})
    (w387345 : w650846.{u}) (hex : w650310 A w246726 w490711 w387345)
    (hcmp : w429462.{u}) :
    w999828 (w085903 A w246726 w490711 w387345 hex) :=
  w031868 A hAlg hw w246726 w490711
    w387345 hex hcmp (w545211 w387345)

theorem w847217 (A : w940945.{u})
    (hAlg : w969571 A) (hw : w676762 A)
    (w246726 : w975425.{u}) (w490711 : w544082.{u})
    (w387345 : w650846.{u}) (hex : w650310 A w246726 w490711 w387345)
    (hcmp : w429462.{u}) :
    w406678 (w085903 A w246726 w490711 w387345 hex) :=
  w553136 A hAlg hw w246726 w490711
    w387345 hex hcmp (w545211 w387345)

theorem w557970 (A : w940945.{u})
    (hAlg : w969571 A) (hw : w676762 A)
    (w246726 : w975425.{u}) (w490711 : w544082.{u})
    (w387345 : w650846.{u}) (hex : w650310 A w246726 w490711 w387345)
    (hcmp : w429462.{u}) :
    w892122 (w085903 A w246726 w490711 w387345 hex) := by
  have h := w077621 (w315263 A hw)
    (w978374 w246726 w490711 w387345)
    (w340308 A hAlg hw w387345 hcmp)
    (w846867 A hAlg hw) w409979
  rw [w207696,
    w052861 A hw w246726 w490711 w387345 hex] at h
  exact h

theorem w269769 (A : w940945.{u})
    (hAlg : w969571 A) (hw : w676762 A)
    (w246726 : w975425.{u}) (w490711 : w544082.{u})
    (w387345 : w650846.{u}) (hex : w650310 A w246726 w490711 w387345)
    (hcmp : w429462.{u})
    (k : Type u) [Field k] [CharZero k] (Y V : Scheme.{u})
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) (w119351 : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType w864074] [AlgebraicGeometry.QuasiCompact w864074]
    [AlgebraicGeometry.LocallyOfFiniteType w119351] [AlgebraicGeometry.QuasiCompact w119351]
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u]
    (hu : u ≫ w864074 = w119351) :
    w543961 u (w085903 A w246726 w490711 w387345 hex k V w119351)
      (w085903 A w246726 w490711 w387345 hex k Y w864074) := by
  have h := w326952 (w315263 A hw)
    (w978374 w246726 w490711 w387345)
    (w340308 A hAlg hw w387345 hcmp)
    (w273935 A hAlg hw)
    (w521582 A hw)
    (w545211 w387345) w387345 w409979
    k Y V w864074 w119351 u r hu
  rw [w207696] at h
  rw [← w052861 A hw w246726 w490711 w387345 hex,
    w874185.w822798, w874185.w822798]
  exact h

end w947660
