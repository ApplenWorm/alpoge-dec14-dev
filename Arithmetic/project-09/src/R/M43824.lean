import Mathlib
import R.M61719
import R.M77542
import R.M97060
import R.M88821
import R.M43726
import R.M43004
import R.M21731
import R.M86067
import R.M56705
import R.M40628
import R.M04974
import R.M20159
import R.M31313
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

structure w092118 where
  w996693 : w993687.{u}
  w063158 : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y], w537749 (w996693 k Y p)
  w785875 : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (K : Type u) [Field K] [CharZero K] [Algebra k K]
    (w441061 : w378854 (Scheme.Hom.ker ((w996693 k Y p).w459464 K)))
    (w937731 : w059955 (w802283 (w996693 k Y p).w398194 K) []),
    w537749 ((w996693 k Y p).w705850 K w441061 w937731)

theorem w077621 (R : w874185.{u})
    (C : w092118.{u}) (hinv : R.w991394)
    (w291879 : R.w892122)
    (w937731 : ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
      (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → w059955 q []) :
    w892122 (R.w428356 C.w996693) := by
  intro k _ _ Y p _ _ _ _ K _ _ _ _ _
  have w974165 : AlgebraicGeometry.LocallyOfFiniteType (w802283 p K) :=
    w546737 p K
  have w380330 : AlgebraicGeometry.QuasiCompact (w802283 p K) :=
    w766797 p K
  have w952325 : w059955
      (w802283 (C.w996693 k Y p).w398194 K)
      ([] : List (v288993 (C.w996693 k Y p).w398194 K).IdealSheafData) :=
    w937731 K (v288993 (C.w996693 k Y p).w398194 K)
      (w802283 (C.w996693 k Y p).w398194 K)
      (w716446.w490826 (C.w996693 k Y p) K)
  have hsq : IsPullback (w485544 p K) ((C.w996693 k Y p).w459464 K)
      (C.w996693 k Y p).emb (w485544 (C.w996693 k Y p).w398194 K) :=
    (w716446.w517079 (C.w996693 k Y p) K).flip
  have w947021 : AlgebraicGeometry.Flat (w485544 (C.w996693 k Y p).w398194 K) :=
    inferInstance
  have w191707 : AlgebraicGeometry.QuasiCompact (C.w996693 k Y p).emb := inferInstance
  have w914224 : AlgebraicGeometry.QuasiCompact ((C.w996693 k Y p).w459464 K) :=
    w836150 hsq
  have w282401 : w378854 (Scheme.Hom.ker ((C.w996693 k Y p).w459464 K)) := by
    rw [w900051 hsq]
    exact w378854.w907255 (C.w996693 k Y p).w607529 _
  exact w095652.w548173 (w291879 k Y p (C.w996693 k Y p) K w282401 w952325)
    (hinv K (v288993 p K) (w802283 p K)
      ((C.w996693 k Y p).w705850 K w282401 w952325)
      (C.w996693 K (v288993 p K) (w802283 p K))
      (C.w785875 k Y p K w282401 w952325)
      (C.w063158 K (v288993 p K) (w802283 p K)))

def w978374 (w246726 : w975425.{u})
    (w490711 : w544082.{u}) (w387345 : w650846.{u}) :
    w092118.{u} where
  w996693 := w238539 w246726 w490711 w387345
  w063158 := fun k _ _ Y p _ _ _ _ => w880878 w246726 w490711 w387345 k Y p
  w785875 := fun k _ _ Y p _ _ _ _ K _ _ _ w441061 w952325 =>
    w012875 w246726 w490711 w387345 k K Y p w441061 w952325

@[simp]
theorem w207696 (w246726 : w975425.{u})
    (w490711 : w544082.{u}) (w387345 : w650846.{u}) :
    (w978374 w246726 w490711 w387345).w996693 = w238539 w246726 w490711 w387345 :=
  rfl

end w947660

end
