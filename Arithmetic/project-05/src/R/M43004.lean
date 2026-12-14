import Mathlib
import R.M61719
import R.M08729
import R.M59985
import R.M20984
import R.M88821
import R.M08767
import R.M21731
import R.M56705
import R.M30912
import R.M20159
import R.M31313
import R.M95276

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

private theorem w849429 {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    AffineSpace.reindex (e.symm : m → n) S ≫ AffineSpace.reindex (e : n → m) S =
      𝟙 (AffineSpace n S) := by
  ext1
  · simp
  · rename_i i
    simp
    show (ConcreteCategory.hom (Scheme.Hom.appTop (AffineSpace.reindex (e.symm : m → n) S)))
        ((ConcreteCategory.hom (Scheme.Hom.appTop (AffineSpace.reindex (e : n → m) S)))
          (AffineSpace.coord S i)) = AffineSpace.coord S i
    simp

private theorem w192470 {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    AffineSpace.reindex (e : n → m) S ≫ AffineSpace.reindex (e.symm : m → n) S =
      𝟙 (AffineSpace m S) := by
  ext1
  · simp
  · rename_i i
    simp
    show (ConcreteCategory.hom (Scheme.Hom.appTop (AffineSpace.reindex (e : n → m) S)))
        ((ConcreteCategory.hom (Scheme.Hom.appTop (AffineSpace.reindex (e.symm : m → n) S)))
          (AffineSpace.coord S i)) = AffineSpace.coord S i
    simp

def w128138 {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    AffineSpace n S ≅ AffineSpace m S where
  hom := AffineSpace.reindex (e.symm : m → n) S
  inv := AffineSpace.reindex (e : n → m) S
  hom_inv_id := w849429 e S
  inv_hom_id := w192470 e S

@[simp]
theorem w935237 {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    (w128138 e S).hom = AffineSpace.reindex (e.symm : m → n) S := rfl

@[simp]
theorem w489121 {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    (w128138 e S).inv = AffineSpace.reindex (e : n → m) S := rfl

theorem w968174 {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    (w128138 e S).hom ≫ (AffineSpace m S ↘ S) = (AffineSpace n S ↘ S) := by
  simp [w128138, AffineSpace.reindex]

theorem w629990 {n m : Type u} (e : n ≃ m) (S : Scheme.{u})
    {Z : Scheme.{u}} (g : S ⟶ Z) :
    (w128138 e S).hom ≫ (AffineSpace m S ↘ S) ≫ g = (AffineSpace n S ↘ S) ≫ g := by
  rw [← Category.assoc, w968174]

theorem w813007 (k : Type u) [Field k] {n m : Type u} (e : n ≃ m) :
    (w128138 e (Spec (CommRingCat.of k))).hom ≫ w643991 k m =
      w643991 k n := by
  exact w968174 e (Spec (CommRingCat.of k))

theorem w877070 (k : Type u) [Field k] {n m : Type u}
    (e : n ≃ m) {Z : Scheme.{u}} (g : Spec (CommRingCat.of k) ⟶ Z) :
    (w128138 e (Spec (CommRingCat.of k))).hom ≫ w643991 k m ≫ g =
      w643991 k n ≫ g := by
  rw [← Category.assoc, w813007]

def w758488 (n : ℕ) : ULift.{u, 0} (Fin n ⊕ Fin 1) ≃ ULift.{u, 0} (Fin (n + 1)) :=
  Equiv.ulift.trans (finSumFinEquiv.trans Equiv.ulift.symm)

def w205911 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (G : w716446 k Y p) (n : ℕ)
    (φ : G.w210473 ≅ w776099 k (ULift.{u, 0} (Fin n))) :
    G.w210473 ⟶ w776099 k (ULift.{u, 0} (Fin (n + 1))) :=
  φ.hom ≫ w918657 k n 1 ≫
    (w128138 (w758488.{u} n) (Spec (CommRingCat.of k))).hom

theorem w268008 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (G : w716446 k Y p) (n : ℕ)
    (φ : G.w210473 ≅ w776099 k (ULift.{u, 0} (Fin n))) :
    AlgebraicGeometry.IsClosedImmersion (w205911 G n φ) := by
  have h : AlgebraicGeometry.IsClosedImmersion
      (φ.hom ≫ w918657 k n 1 ≫
        (w128138 (w758488.{u} n) (Spec (CommRingCat.of k))).hom) :=
    inferInstance
  exact h

theorem w921150 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (G : w716446 k Y p) (n : ℕ)
    (φ : G.w210473 ≅ w776099 k (ULift.{u, 0} (Fin n)))
    (hφ : φ.hom ≫ w643991 k (ULift.{u, 0} (Fin n)) = G.w398194) :
    w205911 G n φ ≫ w643991 k (ULift.{u, 0} (Fin (n + 1))) =
      G.w398194 := by
  have h : w205911 G n φ =
      φ.hom ≫ w918657 k n 1 ≫
        (w128138 (w758488.{u} n) (Spec (CommRingCat.of k))).hom := rfl
  rw [h]
  simp only [Category.assoc]
  rw [w813007, w167544, hφ]

theorem w338301 (w387345 : w650846.{u}) {k : Type u}
    [Field k] [CharZero k] {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)}
    (G : w716446 k Y p) (n : ℕ)
    (φ : G.w210473 ≅ w776099 k (ULift.{u, 0} (Fin n))) :
    w368123 (w643991 k (ULift.{u, 0} (Fin (n + 1))))
      (w205911 G n φ) 1 := by
  have h1 : w368123 (w643991 k (ULift.{u, 0} (Fin n ⊕ Fin 1)))
      (w918657 k n 1) 1 := w333429 w387345 k n 1
  have h2 : w368123 (w643991 k (ULift.{u, 0} (Fin (n + 1))))
      (w918657 k n 1 ≫
        (w128138 (w758488.{u} n) (Spec (CommRingCat.of k))).hom) 1 :=
    h1.w676922 (w128138 (w758488.{u} n) (Spec (CommRingCat.of k)))
      (w643991 k (ULift.{u, 0} (Fin (n + 1))))
      (w813007 k (w758488.{u} n))
  have w799057 : w205911 G n φ =
      φ.hom ≫ w918657 k n 1 ≫
        (w128138 (w758488.{u} n) (Spec (CommRingCat.of k))).hom := rfl
  rw [w799057]
  exact h2.v045989 φ

def w932001 (w387345 : w650846.{u}) {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)} (G : w716446 k Y p) (n : ℕ)
    (φ : G.w210473 ≅ w776099 k (ULift.{u, 0} (Fin n)))
    (hφ : φ.hom ≫ w643991 k (ULift.{u, 0} (Fin n)) = G.w398194) :
    w537749 G where
  w640955 := 1
  dim := n + 1
  toAffine := w205911 G n φ
  w302978 := le_rfl
  w943592 := Nat.succ_le_succ (Nat.zero_le n)
  w471345 := w268008 G n φ
  w672433 := w921150 G n φ hφ
  w258245 := w338301 w387345 G n φ

def w880878 (w246726 : w975425.{u})
    (w937731 : w544082.{u}) (w387345 : w650846.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074] :
    w537749 (w697795 w246726 w937731 w387345 k Y w864074) :=
  w932001 w387345 (w697795 w246726 w937731 w387345 k Y w864074) ((w246726 k Y w864074).choose)
    (Iso.refl _) (by exact Category.id_comp _)

end w947660

end
