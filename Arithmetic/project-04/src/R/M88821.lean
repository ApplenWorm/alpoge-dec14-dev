import Mathlib
import R.M61719
import R.M08729
import R.M97060
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

def w975425 : Prop :=
  ∀ (k : Type u) [Field k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p],
    ∃ (n : ℕ) (e : Y ⟶ w776099 k (ULift.{u} (Fin n))),
      AlgebraicGeometry.IsClosedImmersion e ∧ w378854 e.ker ∧
        e ≫ w643991 k (ULift.{u} (Fin n)) = p

def w544082 : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ),
    w059955 (w643991 k (ULift.{u} (Fin n)))
      ([] : List (w776099 k (ULift.{u} (Fin n))).IdealSheafData)

def w650846 : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ),
    AlgebraicGeometry.Smooth (w643991 k (ULift.{u} (Fin n)))

def w429462 : Prop :=
  ∀ (k : Type u) [Field k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p] (n m : ℕ)
    (e₁ : Y ⟶ w776099 k (ULift.{u} (Fin n)))
    [AlgebraicGeometry.IsClosedImmersion e₁]
    (e₂ : Y ⟶ w776099 k (ULift.{u} (Fin m)))
    [AlgebraicGeometry.IsClosedImmersion e₂],
    e₁ ≫ w643991 k (ULift.{u} (Fin n)) = p →
    e₂ ≫ w643991 k (ULift.{u} (Fin m)) = p →
    ∃ Φ : w776099 k (ULift.{u} (Fin n ⊕ Fin m)) ≅
            w776099 k (ULift.{u} (Fin n ⊕ Fin m)),
      Φ.hom ≫ w643991 k (ULift.{u} (Fin n ⊕ Fin m)) =
          w643991 k (ULift.{u} (Fin n ⊕ Fin m)) ∧
        AffineSpace.homOfVector p (w344130 n m e₁) ≫ Φ.hom =
          AffineSpace.homOfVector p (w007219 n m e₂)

abbrev w364034 : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y], w129261 Y

def w999828 (R : w364034.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y V : Scheme.{u})
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) (w119351 : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType w864074] [AlgebraicGeometry.QuasiCompact w864074]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType w119351] [AlgebraicGeometry.QuasiCompact w119351]
    [AlgebraicGeometry.IsReduced V] [AlgebraicGeometry.IsAffine V]
    (φ : V ⟶ Y) [AlgebraicGeometry.IsOpenImmersion φ],
    φ ≫ w864074 = w119351 → w543961 φ (R k V w119351) (R k Y w864074)

def w406678 (R : w364034.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y W : Scheme.{u})
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) (w518100 : W ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType w864074] [AlgebraicGeometry.QuasiCompact w864074]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType w518100] [AlgebraicGeometry.QuasiCompact w518100]
    [AlgebraicGeometry.IsReduced W] [AlgebraicGeometry.IsAffine W]
    (φ : W ⟶ Y) [AlgebraicGeometry.Etale φ],
    φ ≫ w864074 = w518100 → (∀ y : ↥Y, ∃ w : ↥W, φ.base w = y) →
    w095652 φ (R k W w518100) (R k Y w864074)

def w892122 (R : w364034.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (K : Type u) [Field K] [CharZero K] [Algebra k K]
    [AlgebraicGeometry.IsReduced (v288993 p K)]
    [AlgebraicGeometry.IsAffine (v288993 p K)],
    w095652 (w485544 p K)
      (R K (v288993 p K) (w802283 p K)) (R k Y p)

def w193475 (R : w364034.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) (B : w129261 Y) : Prop :=
  ∀ (W : Scheme.{u}) (q : W ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    [AlgebraicGeometry.IsReduced W] [AlgebraicGeometry.IsAffine W]
    (φ : W ⟶ Y) [AlgebraicGeometry.Etale φ],
    φ ≫ p = q → (∀ y : ↥Y, ∃ w : ↥W, φ.base w = y) → w095652 φ (R k W q) B

def w764544 (R : w364034.{u}) : Prop :=
  w406678 R →
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y],
    ∃ B : w129261 Y, (∀ i, i < B.length → B.center i ≠ ⊤) ∧ w193475 R k Y p B

def w097101 (R : w364034.{u}) : Prop :=
  w999828 R → w892122 R →
  ∀ F : w748736.{u},
    (∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
      [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
      w193475 R k X f (F k X f)) →
    w857401 F

end w947660
