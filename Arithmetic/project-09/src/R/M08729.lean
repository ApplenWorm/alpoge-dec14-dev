import Mathlib

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

abbrev w776099 (k : Type u) [Field k] (n : Type u) : Scheme.{u} :=
  AlgebraicGeometry.AffineSpace n (Spec (CommRingCat.of k))

abbrev w643991 (k : Type u) [Field k] (n : Type u) :
    w776099 k n ⟶ Spec (CommRingCat.of k) :=
  w776099 k n ↘ Spec (CommRingCat.of k)

def w317148 {k : Type u} [Field k] {Y : Scheme.{u}} {n : Type u}
    (f : Y ⟶ w776099 k n) (i : n) : Γ(Y, ⊤) :=
  f.appTop (AffineSpace.coord (Spec (CommRingCat.of k)) i)

@[simp]
theorem w817222 {k : Type u} [Field k] {Y : Scheme.{u}} {n : Type u}
    (f : Y ⟶ w776099 k n) (i : n) :
    w317148 f i = f.appTop (AffineSpace.coord (Spec (CommRingCat.of k)) i) := rfl

def w344130 {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ w776099 k (ULift.{u} (Fin n))) :
    ULift.{u} (Fin n ⊕ Fin m) → Γ(Y, ⊤) :=
  fun i => Sum.elim (fun a => w317148 f (ULift.up a)) (fun _ => 0) i.down

@[simp]
theorem w822699 {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ w776099 k (ULift.{u} (Fin n))) (a : Fin n) :
    w344130 n m f (ULift.up (Sum.inl a)) = w317148 f (ULift.up a) := rfl

@[simp]
theorem w342170 {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ w776099 k (ULift.{u} (Fin n))) (b : Fin m) :
    w344130 n m f (ULift.up (Sum.inr b)) = 0 := rfl

def w007219 {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ w776099 k (ULift.{u} (Fin m))) :
    ULift.{u} (Fin n ⊕ Fin m) → Γ(Y, ⊤) :=
  fun i => Sum.elim (fun _ => 0) (fun b => w317148 f (ULift.up b)) i.down

@[simp]
theorem w989846 {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ w776099 k (ULift.{u} (Fin m))) (a : Fin n) :
    w007219 n m f (ULift.up (Sum.inl a)) = 0 := rfl

@[simp]
theorem w947276 {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ w776099 k (ULift.{u} (Fin m))) (b : Fin m) :
    w007219 n m f (ULift.up (Sum.inr b)) = w317148 f (ULift.up b) := rfl

end w947660
