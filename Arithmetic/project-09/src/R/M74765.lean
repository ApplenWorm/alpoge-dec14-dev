import Mathlib
import R.M26590
import R.M25312
import R.M69130

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace w947660

private theorem w046090 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P I : X.IdealSheafData) :
    ∀ (U : X.affineOpens) (f : Γ(X, U.1)),
      Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
          (@w153257 k _ _ _ (w574930 k p U.1) (P.ideal U) (I.ideal U)) =
        @w153257 k _ _ _ (w574930 k p (X.affineBasicOpen f).1)
          (P.ideal (X.affineBasicOpen f)) (I.ideal (X.affineBasicOpen f)) := by
  intro U f
  have w581553 : IsAffineOpen U.1 := U.2
  let w146699 : Algebra k Γ(X, U.1) := w574930 k p U.1
  let w991407 : Algebra k Γ(X, X.basicOpen f) := w574930 k p (X.basicOpen f)
  let w572521 : Algebra Γ(X, U.1) Γ(X, X.basicOpen f) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom.toAlgebra
  have w719260 : IsScalarTower k Γ(X, U.1) Γ(X, X.basicOpen f) :=
    w691519 k p U.1 f rfl rfl rfl
  have loc : IsLocalization.Away f Γ(X, X.basicOpen f) := w581553.isLocalization_basicOpen f
  have w548667 : Module.FinitePresentation Γ(X, U.1) (KaehlerDifferential k Γ(X, U.1)) :=
    w595783 k p U rfl
  have w318652 : IsNoetherianRing Γ(X, U.1) := w411460 k p U rfl
  have hP : (P.ideal U).FG := IsNoetherian.noetherian _
  have key := w190279 (S' := Γ(X, X.basicOpen f)) k f hP (I.ideal U)
  rw [← P.map_ideal_basicOpen U f, ← I.map_ideal_basicOpen U f]
  exact key

noncomputable def w259068 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P I : X.IdealSheafData) : X.IdealSheafData where
  ideal U := @w153257 k _ _ _ (w574930 k p U.1) (P.ideal U) (I.ideal U)
  map_ideal_basicOpen := w046090 k p P I

@[simp] theorem w920631 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P I : X.IdealSheafData) (U : X.affineOpens) :
    (w259068 k p P I).ideal U =
      @w153257 k _ _ _ (w574930 k p U.1) (P.ideal U) (I.ideal U) :=
  rfl

theorem w753244 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (P I : X.IdealSheafData) :
    I ≤ w259068 k p P I := by
  intro U
  exact @w791376 k _ _ _ (w574930 k p U.1) (P.ideal U) (I.ideal U)

theorem w587408 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (P : X.IdealSheafData) :
    Monotone (w259068 k p P) := by
  intro I J h U
  exact @w680396 k _ _ _ (w574930 k p U.1) (P.ideal U)
    (I.ideal U) (J.ideal U) (h U)

theorem w176009 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P I : X.IdealSheafData) :
    w259068 k p P I ≤ w589244 k p I := by
  intro U
  exact @w932702 k _ _ _ (w574930 k p U.1) (P.ideal U) (I.ideal U)

noncomputable def w376506 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) : ℕ → X.IdealSheafData → X.IdealSheafData
  | 0, I => I
  | (r + 1), I => w259068 k p P (w376506 k p P r I)

@[simp] theorem w332671 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P I : X.IdealSheafData) : w376506 k p P 0 I = I :=
  rfl

theorem w143696 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r : ℕ) (I : X.IdealSheafData) :
    w376506 k p P (r + 1) I =
      w259068 k p P (w376506 k p P r I) :=
  rfl

theorem w198215 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P I : X.IdealSheafData) :
    w376506 k p P 1 I = w259068 k p P I :=
  rfl

theorem w818686 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r s : ℕ) (I : X.IdealSheafData) :
    w376506 k p P (r + s) I =
      w376506 k p P r (w376506 k p P s I) := by
  induction r with
  | zero =>
      rw [Nat.zero_add, w332671]
  | succ r ih =>
      have hrs : r + 1 + s = (r + s) + 1 := by omega
      rw [hrs, w143696, w143696, ih]

@[simp] theorem w494254 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r : ℕ) (I : X.IdealSheafData) (U : X.affineOpens) :
    (w376506 k p P r I).ideal U =
      @w191813 k _ _ _ (w574930 k p U.1) (P.ideal U) r (I.ideal U) := by
  induction r with
  | zero =>
      rw [w332671,
        @w992961 k _ _ _ (w574930 k p U.1) (P.ideal U) (I.ideal U)]
  | succ r ih =>
      rw [w143696, w920631, ih,
        @w167359 k _ _ _ (w574930 k p U.1) (P.ideal U) r (I.ideal U)]

theorem w269816 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r : ℕ) (I : X.IdealSheafData) :
    I ≤ w376506 k p P r I := by
  induction r with
  | zero => exact le_of_eq (w332671 k p P I).symm
  | succ r ih =>
      rw [w143696]
      exact le_trans ih (w753244 k p P (w376506 k p P r I))

theorem w889087 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r : ℕ) :
    Monotone (w376506 k p P r) := by
  induction r with
  | zero =>
      intro I J h
      rw [w332671, w332671]
      exact h
  | succ r ih =>
      intro I J h
      rw [w143696, w143696]
      exact w587408 k p P (ih h)

theorem w519525 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) {r r' : ℕ} (h : r ≤ r') (I : X.IdealSheafData) :
    w376506 k p P r I ≤ w376506 k p P r' I := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [w818686 k p P r s I]
  exact w889087 k p P r (w269816 k p P s I)

theorem w803401 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r : ℕ) (I : X.IdealSheafData) :
    w376506 k p P r I ≤ w636749 k p r I := by
  induction r with
  | zero =>
      exact le_of_eq
        ((w332671 k p P I).trans (w022924 k p I).symm)
  | succ r ih =>
      rw [w143696, w354027]
      exact le_trans
        (w176009 k p P (w376506 k p P r I))
        (w629314 k p ih)

end w947660
