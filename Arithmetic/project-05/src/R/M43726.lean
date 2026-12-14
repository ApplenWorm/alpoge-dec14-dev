import Mathlib
import R.M08729
import R.M97060
import R.M88821
import R.M43004
import R.M21731
import R.M56705
import R.M20159
import R.M31313
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

theorem w596590 (k K : Type u) [Field k] [Field K] [Algebra k K]
    (n : Type u) :
    ∃ e : v288993 (w643991 k n) K ≅ w776099 K n,
      e.hom ≫ w643991 K n = w802283 (w643991 k n) K := by
  have h1 : IsPullback (w485544 (w643991 k n) K)
      (w802283 (w643991 k n) K) (w643991 k n)
      (w130682 k K) := IsPullback.of_hasPullback _ _
  have h2 : IsPullback (AlgebraicGeometry.AffineSpace.map n (w130682 k K))
      (w643991 K n) (w643991 k n) (w130682 k K) :=
    AlgebraicGeometry.AffineSpace.isPullback_map (n := n) (w130682 k K)
  exact ⟨h1.isoIsPullback _ _ h2, h1.isoIsPullback_hom_snd _ _ h2⟩

def w551911 (k K : Type u) [Field k] [Field K] [Algebra k K] (n : Type u) :
    v288993 (w643991 k n) K ≅ w776099 K n :=
  (w596590 k K n).choose

@[simp]
theorem w490338 (k K : Type u) [Field k] [Field K] [Algebra k K]
    (n : Type u) :
    (w551911 k K n).hom ≫ w643991 K n =
      w802283 (w643991 k n) K :=
  (w596590 k K n).choose_spec

theorem w602240 (k K : Type u) [Field k] [Field K]
    [Algebra k K] (n : Type u) {Z : Scheme.{u}} (g : Spec (CommRingCat.of K) ⟶ Z) :
    (w551911 k K n).hom ≫ w643991 K n ≫ g =
      w802283 (w643991 k n) K ≫ g := by
  rw [← Category.assoc, w490338]

private theorem w330979
    (w246726 : w975425.{u}) (w937731 : w544082.{u})
    (w387345 : w650846.{u}) (k K : Type u) [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
    (w441061 : w378854
      (Scheme.Hom.ker ((w697795 w246726 w937731 w387345 k Y w864074).w459464 K)))
    (w952325 : w059955
      (w802283 (w697795 w246726 w937731 w387345 k Y w864074).w398194 K) []) :
    ((w697795 w246726 w937731 w387345 k Y w864074).w705850 K w441061 w952325).w210473 =
      v288993 (w643991 k (ULift.{u, 0} (Fin (w246726 k Y w864074).choose))) K :=
  rfl

def w480992
    (w246726 : w975425.{u}) (w937731 : w544082.{u})
    (w387345 : w650846.{u}) (k K : Type u) [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
    (w441061 : w378854
      (Scheme.Hom.ker ((w697795 w246726 w937731 w387345 k Y w864074).w459464 K)))
    (w952325 : w059955
      (w802283 (w697795 w246726 w937731 w387345 k Y w864074).w398194 K) []) :
    ((w697795 w246726 w937731 w387345 k Y w864074).w705850 K w441061 w952325).w210473 ≅
      w776099 K (ULift.{u, 0} (Fin (w246726 k Y w864074).choose)) :=
  eqToIso (w330979 w246726 w937731 w387345 k K Y w864074 w441061 w952325) ≪≫
    w551911 k K (ULift.{u, 0} (Fin (w246726 k Y w864074).choose))

private theorem w694280
    (w246726 : w975425.{u}) (w937731 : w544082.{u})
    (w387345 : w650846.{u}) (k K : Type u) [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
    (w441061 : w378854
      (Scheme.Hom.ker ((w697795 w246726 w937731 w387345 k Y w864074).w459464 K)))
    (w952325 : w059955
      (w802283 (w697795 w246726 w937731 w387345 k Y w864074).w398194 K) []) :
    (w480992 w246726 w937731 w387345 k K Y w864074 w441061 w952325).hom ≫
        w643991 K (ULift.{u, 0} (Fin (w246726 k Y w864074).choose)) =
      ((w697795 w246726 w937731 w387345 k Y w864074).w705850 K w441061 w952325).w398194 := by
  have h2 : (w551911 k K (ULift.{u, 0} (Fin (w246726 k Y w864074).choose))).hom ≫
      w643991 K (ULift.{u, 0} (Fin (w246726 k Y w864074).choose)) =
      ((w697795 w246726 w937731 w387345 k Y w864074).w705850 K w441061 w952325).w398194 :=
    w490338 k K _
  have h3 : (𝟙 (v288993 (w643991 k (ULift.{u, 0} (Fin (w246726 k Y w864074).choose))) K) ≫
        (w551911 k K (ULift.{u, 0} (Fin (w246726 k Y w864074).choose))).hom) ≫
      w643991 K (ULift.{u, 0} (Fin (w246726 k Y w864074).choose)) =
      ((w697795 w246726 w937731 w387345 k Y w864074).w705850 K w441061 w952325).w398194 := by
    rw [Category.id_comp]
    exact h2
  exact h3

def w012875
    (w246726 : w975425.{u}) (w937731 : w544082.{u})
    (w387345 : w650846.{u}) (k K : Type u) [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
    (w441061 : w378854
      (Scheme.Hom.ker ((w697795 w246726 w937731 w387345 k Y w864074).w459464 K)))
    (w952325 : w059955
      (w802283 (w697795 w246726 w937731 w387345 k Y w864074).w398194 K) []) :
    w537749
      ((w697795 w246726 w937731 w387345 k Y w864074).w705850 K w441061 w952325) :=
  w932001 w387345
    ((w697795 w246726 w937731 w387345 k Y w864074).w705850 K w441061 w952325)
    (w246726 k Y w864074).choose
    (w480992 w246726 w937731 w387345 k K Y w864074 w441061 w952325)
    (w694280 w246726 w937731 w387345 k K Y w864074 w441061 w952325)

end w947660

end
