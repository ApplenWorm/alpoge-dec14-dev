import Mathlib
import R.M30114
import R.M61719
import R.M97060
import R.M88821
import R.M87881
import R.M64701
import R.M21731
import R.M40490
import R.M16510
import R.M04974
import R.M01475
import R.M20159
import R.M31313
import R.M95276
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace w947660

private theorem w063225 (A : w940945.{u}) (k : Type u) [Field k] [CharZero k]
    (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I J : X.IdealSheafData) (hIJ : I = J)
    (hI : w378854 I) (w513829 : w378854 J)
    (E : List X.IdealSheafData) (hE w745764 : w059955 p E) :
    (A k X p I hI E hE).tow129261 = (A k X p J w513829 E w745764).tow129261 := by
  subst hIJ
  rfl

private theorem w547296 {X X' : Scheme.{u}} {φ : X' ⟶ X}
    {s1 s2 : w129261 X'} {t : w129261 X} (h : s1 = s2) (H : w543961 φ s1 t) :
    w543961 φ s2 t := by
  subst h
  exact H

theorem w882985
    (A : w940945.{u}) (hA : w969571 A) (hw : w676762 A)
    (k : Type u) [Field k] [CharZero k] (Y Y' : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) (p' : Y' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p'] [AlgebraicGeometry.QuasiCompact p']
    [AlgebraicGeometry.IsReduced Y'] [AlgebraicGeometry.IsAffine Y']
    (D : w716446 k Y p) (D' : w716446 k Y' p')
    (φ : D'.w210473 ⟶ D.w210473) [AlgebraicGeometry.Smooth φ] (ψ : Y' ⟶ Y)
    (hφ : φ ≫ D.w398194 = D'.w398194)
    (hsq : IsPullback D'.emb ψ φ D.emb) :
    w543961 ψ (w315263 A hw k Y' p' D')
      (w315263 A hw k Y p D) := by
  have : AlgebraicGeometry.Flat φ := inferInstance
  have : AlgebraicGeometry.QuasiCompact D.emb := inferInstance
  have : AlgebraicGeometry.QuasiCompact D'.emb := inferInstance
  have w441061 : D'.emb.ker = D.emb.ker.comap φ :=
    w900051 hsq.flip
  have hI' : w378854 (D.emb.ker.comap φ) := w441061 ▸ D'.w607529
  have w745764 : w059955 D'.w398194
      (List.map (fun Z => Z.comap φ) ([] : List D.w210473.IdealSheafData)) := D'.w113245
  have h0 := hA.w903435 k D.w210473 D.w398194 D.emb.ker
      D.w607529 [] D.w113245 D'.w210473 D'.w398194 φ hφ hI' w745764
  have hpb : w543961 φ (D'.w386473 A).w481659 (D.w386473 A).w481659 := by
    rw [w716446.w986024, w716446.w986024]
    exact w547296
      (w063225 A k D'.w210473 D'.w398194
        (D.emb.ker.comap φ) D'.emb.ker w441061.symm hI' _ [] w745764 _) h0
  have w049506 : AlgebraicGeometry.Flat
      (show (D'.w386473 A).w210473 ⟶ (D.w386473 A).w210473 from φ) :=
    (inferInstance : AlgebraicGeometry.Flat φ)
  rw [w780760, w780760]
  exact (w152626 (D.w386473 A) (D'.w386473 A) φ ψ
    hsq.flip hpb).w170922 _ _

theorem w273935
    (A : w940945.{u}) (hA : w969571 A) (hw : w676762 A) :
    w874185.w021296 (w315263 A hw) := by
  intro k _ _ Y Y' p p' _ _ _ _ _ _ _ _ D D' φ _ ψ hφ hsq
  exact w882985 A hA hw k Y Y' p p' D D' φ ψ hφ hsq

theorem w087109
    (A : w940945.{u}) (hA : w969571 A) (hw : w676762 A)
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    (D : w716446 k Y p) (K : Type u) [Field K] [CharZero K] [Algebra k K]
    [AlgebraicGeometry.IsReduced (v288993 p K)]
    (w441061 : w378854 (D.w459464 K).ker)
    (w937731 : w059955 (w802283 D.w398194 K)
      ([] : List (v288993 D.w398194 K).IdealSheafData)) :
    haveI : AlgebraicGeometry.IsAffine (v288993 p K) := w035985 p K
    haveI : AlgebraicGeometry.LocallyOfFiniteType (w802283 p K) :=
      w546737 p K
    haveI : AlgebraicGeometry.QuasiCompact (w802283 p K) :=
      w766797 p K
    w095652 (w485544 p K)
      (w315263 A hw K (v288993 p K) (w802283 p K)
        (D.w705850 K w441061 w937731))
      (w315263 A hw k Y p D) := by
  have : AlgebraicGeometry.IsAffine (v288993 p K) := w035985 p K
  have : AlgebraicGeometry.LocallyOfFiniteType (w802283 p K) :=
    w546737 p K
  have : AlgebraicGeometry.QuasiCompact (w802283 p K) :=
    w766797 p K
  have : AlgebraicGeometry.IsAffine (v288993 D.w398194 K) :=
    w716446.w443940 D K
  have : AlgebraicGeometry.Smooth (w802283 D.w398194 K) :=
    w716446.w490826 D K
  have : AlgebraicGeometry.LocallyOfFiniteType (w802283 D.w398194 K) :=
    w716446.w476610 D K
  have : AlgebraicGeometry.QuasiCompact (w802283 D.w398194 K) :=
    w716446.w016164 D K
  have : AlgebraicGeometry.Flat (w485544 D.w398194 K) := inferInstance
  have : AlgebraicGeometry.Surjective (w485544 p K) := inferInstance
  have : AlgebraicGeometry.QuasiCompact D.emb := inferInstance
  have : AlgebraicGeometry.QuasiCompact (D.w459464 K) := inferInstance
  show w095652 (w485544 p K)
      (w315263 A hw K (v288993 p K) (w802283 p K)
        (D.w705850 K w441061 w937731))
      (w315263 A hw k Y p D)
  have w809009 : (D.w459464 K).ker
      = D.emb.ker.comap (w485544 D.w398194 K) :=
    w900051 (D.w517079 K).flip
  have hI' : w378854 (D.emb.ker.comap (w485544 D.w398194 K)) :=
    w809009 ▸ w441061
  have w745764 : w059955 (w802283 D.w398194 K)
      (List.map (fun Z => Z.comap (w485544 D.w398194 K))
        ([] : List D.w210473.IdealSheafData)) := w937731
  have h0 := hA.base_change k D.w210473 D.w398194 D.emb.ker D.w607529
      [] D.w113245 K (algebraMap k K) hI' w745764
  have hpb : w543961 (w485544 D.w398194 K)
      ((D.w705850 K w441061 w937731).w386473 A).w481659
      (D.w386473 A).w481659 := by
    rw [w716446.w986024, w716446.w986024]
    exact w547296
      (w063225 A K (v288993 D.w398194 K)
        (w802283 D.w398194 K)
        (D.emb.ker.comap (w485544 D.w398194 K)) (D.w459464 K).ker
        w809009.symm hI' _ [] w745764 _) h0
  have w049506 : AlgebraicGeometry.Flat
      (show ((D.w705850 K w441061 w937731).w386473 A).w210473 ⟶
          (D.w386473 A).w210473 from w485544 D.w398194 K) :=
    (inferInstance : AlgebraicGeometry.Flat (w485544 D.w398194 K))
  rw [w780760, w780760]
  refine w543961.w690804 ?_ ?_
  · exact (w152626 (D.w386473 A)
      ((D.w705850 K w441061 w937731).w386473 A) (w485544 D.w398194 K)
      (w485544 p K) (D.w517079 K).flip hpb).w170922 _ _
  · intro i hi
    exact w129261.w604245 ((D.w386473 A).w344573 _) hi

theorem w846867
    (A : w940945.{u}) (hA : w969571 A) (hw : w676762 A) :
    w874185.w892122 (w315263 A hw) := by
  intro k _ _ Y p _ _ _ _ D K _ _ _ _ w441061 w937731
  exact w087109 A hA hw k Y p D K w441061 w937731

end w947660
