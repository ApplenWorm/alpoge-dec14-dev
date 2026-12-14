import Mathlib
import R.M61719
import R.M97060
import R.M88821
import R.M40490
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace w947660

theorem w546737 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    (K : Type u) [Field K] [Algebra k K] :
    AlgebraicGeometry.LocallyOfFiniteType (w802283 p K) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback p (w130682 k K))
    (inferInstanceAs (AlgebraicGeometry.LocallyOfFiniteType p))

theorem w766797 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.QuasiCompact p]
    (K : Type u) [Field K] [Algebra k K] :
    AlgebraicGeometry.QuasiCompact (w802283 p K) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback p (w130682 k K))
    (inferInstanceAs (AlgebraicGeometry.QuasiCompact p))

theorem w381061 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (K : Type u) [Field K] [Algebra k K] :
    AlgebraicGeometry.Smooth (w802283 p K) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback p (w130682 k K))
    (inferInstanceAs (AlgebraicGeometry.Smooth p))

structure w716446 (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) where
  w210473 : Scheme.{u}
  w398194 : w210473 ⟶ Spec (CommRingCat.of k)
  emb : Y ⟶ w210473
  w517248 : AlgebraicGeometry.IsAffine w210473
  w351380 : AlgebraicGeometry.Smooth w398194
  w480141 : AlgebraicGeometry.LocallyOfFiniteType w398194
  w874195 : AlgebraicGeometry.QuasiCompact w398194
  w137800 : AlgebraicGeometry.IsClosedImmersion emb
  w607529 : w378854 emb.ker
  comp_eq : emb ≫ w398194 = p
  w113245 : w059955 w398194 ([] : List w210473.IdealSheafData)

namespace w716446

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
  {p : Y ⟶ Spec (CommRingCat.of k)}

instance w806859 (D : w716446 k Y p) :
    AlgebraicGeometry.IsAffine D.w210473 := D.w517248

instance w317228 (D : w716446 k Y p) :
    AlgebraicGeometry.Smooth D.w398194 := D.w351380

instance w895013 (D : w716446 k Y p) :
    AlgebraicGeometry.LocallyOfFiniteType D.w398194 :=
  D.w480141

instance w631664 (D : w716446 k Y p) :
    AlgebraicGeometry.QuasiCompact D.w398194 := D.w874195

instance w116230 (D : w716446 k Y p) :
    AlgebraicGeometry.IsClosedImmersion D.emb := D.w137800

end w716446

def w451611 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (A : Scheme.{u}) [AlgebraicGeometry.IsAffine A]
    (q : A ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (e : Y ⟶ A) [AlgebraicGeometry.IsClosedImmersion e]
    (w441061 : w378854 e.ker) (hcomp : e ≫ q = p)
    (w937731 : w059955 q ([] : List A.IdealSheafData)) :
    w716446 k Y p where
  w210473 := A
  w398194 := q
  emb := e
  w517248 := inferInstance
  w351380 := inferInstance
  w480141 := inferInstance
  w874195 := inferInstance
  w137800 := inferInstance
  w607529 := w441061
  comp_eq := hcomp
  w113245 := w937731

namespace w716446

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
  {p : Y ⟶ Spec (CommRingCat.of k)}

private theorem w700821 (D : w716446 k Y p) (K : Type u) [Field K]
    [Algebra k K] :
    (w485544 p K ≫ D.emb) ≫ D.w398194 =
      w802283 p K ≫ w130682 k K := by
  rw [Category.assoc, D.comp_eq]
  exact pullback.condition

def w459464 (D : w716446 k Y p) (K : Type u) [Field K] [Algebra k K] :
    v288993 p K ⟶ v288993 D.w398194 K :=
  pullback.lift (w485544 p K ≫ D.emb) (w802283 p K)
    (w700821 D K)

@[simp]
theorem w769125 (D : w716446 k Y p) (K : Type u) [Field K]
    [Algebra k K] :
    D.w459464 K ≫ w485544 D.w398194 K = w485544 p K ≫ D.emb :=
  pullback.lift_fst _ _ _

@[simp]
theorem w453978 (D : w716446 k Y p) (K : Type u)
    [Field K] [Algebra k K] :
    D.w459464 K ≫ w802283 D.w398194 K = w802283 p K :=
  pullback.lift_snd _ _ _

theorem w517079 (D : w716446 k Y p) (K : Type u) [Field K]
    [Algebra k K] :
    IsPullback (D.w459464 K) (w485544 p K) (w485544 D.w398194 K)
      D.emb := by
  have w619423 : IsPullback (D.w459464 K ≫ w802283 D.w398194 K)
      (w485544 p K) (w130682 k K) (D.emb ≫ D.w398194) := by
    rw [w453978 D K, D.comp_eq]
    exact (IsPullback.of_hasPullback p (w130682 k K)).flip
  exact IsPullback.of_right w619423 (w769125 D K)
    (IsPullback.of_hasPullback D.w398194 (w130682 k K)).flip

theorem w937614 (D : w716446 k Y p) (K : Type u) [Field K]
    [Algebra k K] : AlgebraicGeometry.IsClosedImmersion (D.w459464 K) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (w517079 D K).flip D.w137800

instance w469946 (D : w716446 k Y p) (K : Type u) [Field K]
    [Algebra k K] : AlgebraicGeometry.IsClosedImmersion (D.w459464 K) :=
  w937614 D K

theorem w443940 (D : w716446 k Y p) (K : Type u) [Field K]
    [Algebra k K] : AlgebraicGeometry.IsAffine (v288993 D.w398194 K) :=
  w035985 D.w398194 K

theorem w490826 (D : w716446 k Y p) (K : Type u) [Field K]
    [Algebra k K] :
    AlgebraicGeometry.Smooth (w802283 D.w398194 K) :=
  w381061 D.w398194 K

theorem w476610 (D : w716446 k Y p) (K : Type u)
    [Field K] [Algebra k K] :
    AlgebraicGeometry.LocallyOfFiniteType (w802283 D.w398194 K) :=
  w546737 D.w398194 K

theorem w016164 (D : w716446 k Y p) (K : Type u)
    [Field K] [Algebra k K] :
    AlgebraicGeometry.QuasiCompact (w802283 D.w398194 K) :=
  w766797 D.w398194 K

def w705850 (D : w716446 k Y p) (K : Type u) [Field K] [CharZero K]
    [Algebra k K]
    (w441061 : w378854 (D.w459464 K).ker)
    (w937731 : w059955 (w802283 D.w398194 K)
      ([] : List (v288993 D.w398194 K).IdealSheafData)) :
    w716446 K (v288993 p K) (w802283 p K) where
  w210473 := v288993 D.w398194 K
  w398194 := w802283 D.w398194 K
  emb := D.w459464 K
  w517248 := w443940 D K
  w351380 := w490826 D K
  w480141 := w476610 D K
  w874195 := w016164 D K
  w137800 := w937614 D K
  w607529 := w441061
  comp_eq := w453978 D K
  w113245 := w937731

end w716446

abbrev w874185 : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y], w716446 k Y p → w129261 Y

abbrev w993687 : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y], w716446 k Y p

def w874185.w428356 (R : w874185.{u}) (S : w993687.{u}) :
    w364034.{u} :=
  fun k _ _ Y p _ _ _ _ => R k Y p (S k Y p)

@[simp]
theorem w874185.w822798 (R : w874185.{u}) (S : w993687.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] :
    R.w428356 S k Y p = R k Y p (S k Y p) := rfl

def w874185.w246880 (R : w874185.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : w716446 k Y p) (i : ℕ),
    i < (R k Y p D).length → (R k Y p D).center i ≠ ⊤

def w874185.w021296 (R : w874185.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y Y' : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) (p' : Y' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p'] [AlgebraicGeometry.QuasiCompact p']
    [AlgebraicGeometry.IsReduced Y'] [AlgebraicGeometry.IsAffine Y']
    (D : w716446 k Y p) (D' : w716446 k Y' p')
    (φ : D'.w210473 ⟶ D.w210473) [AlgebraicGeometry.Smooth φ] (ψ : Y' ⟶ Y),
    φ ≫ D.w398194 = D'.w398194 →
    IsPullback D'.emb ψ φ D.emb →
    w543961 ψ (R k Y' p' D') (R k Y p D)

def w874185.w892122 (R : w874185.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : w716446 k Y p) (K : Type u) [Field K]
    [CharZero K] [Algebra k K] [AlgebraicGeometry.IsReduced (v288993 p K)]
    (w441061 : w378854 (D.w459464 K).ker)
    (w937731 : w059955 (w802283 D.w398194 K)
      ([] : List (v288993 D.w398194 K).IdealSheafData)),
    haveI : AlgebraicGeometry.IsAffine (v288993 p K) := w035985 p K
    haveI : AlgebraicGeometry.LocallyOfFiniteType (w802283 p K) :=
      w546737 p K
    haveI : AlgebraicGeometry.QuasiCompact (w802283 p K) :=
      w766797 p K
    w095652 (w485544 p K)
      (R K (v288993 p K) (w802283 p K) (D.w705850 K w441061 w937731))
      (R k Y p D)

end w947660

end
