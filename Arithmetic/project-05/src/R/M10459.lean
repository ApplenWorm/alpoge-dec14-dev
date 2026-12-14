import Mathlib
import R.M26590
import R.M29553
import R.M62299
import R.M66133
import R.M88987
import R.M49967
import R.M27649

universe u

open AlgebraicGeometry CategoryTheory

namespace w947660

variable {X : Scheme.{u}}

def w768882 (I : X.IdealSheafData) (m : ℕ) : Prop :=
  ∀ x : X, w900427 I x ≤ (m : ℕ∞)

theorem w152092 (I : X.IdealSheafData) (m : ℕ) :
    w768882 I m ↔ ∀ x : X, w900427 I x ≤ (m : ℕ∞) := Iff.rfl

structure w196291 (I : X.IdealSheafData) (m : ℕ) : Prop where
  w916535 : w768882 I m
  w518603 : (w185976 I m).Nonempty

def w495496 (m : ℕ) : ℕ := (List.range' 1 m).foldr Nat.lcm 1

theorem w768143 (m : ℕ) : w495496 m = (List.range' 1 m).foldr Nat.lcm 1 := rfl

theorem w568299 : w495496 1 = 1 := rfl

def w827359 (m : ℕ) : ℕ := if m ≤ 1 then 1 else (m - 1) * w495496 m

theorem w556206 {m : ℕ} (h : m ≤ 1) : w827359 m = 1 := by
  show (if m ≤ 1 then 1 else (m - 1) * w495496 m) = 1
  exact if_pos h

theorem w727360 {m : ℕ} (h : 2 ≤ m) : w827359 m = (m - 1) * w495496 m := by
  show (if m ≤ 1 then 1 else (m - 1) * w495496 m) = (m - 1) * w495496 m
  exact if_neg (by omega)

theorem w609792 : w827359 1 = 1 := w556206 le_rfl

noncomputable def w392226 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (m s : ℕ) : X.IdealSheafData :=
  ⨆ c : {c : ℕ → ℕ // s ≤ ∑ j ∈ Finset.range m, (m - j) * c j},
    ((List.range m).map (fun j => w636749 k p j I ^ (c.1 j))).prod

theorem w616736 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (m s : ℕ) :
    w392226 k p I m s =
      ⨆ c : {c : ℕ → ℕ // s ≤ ∑ j ∈ Finset.range m, (m - j) * c j},
        ((List.range m).map (fun j => w636749 k p j I ^ (c.1 j))).prod := rfl

noncomputable def w460834 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (m : ℕ) : X.IdealSheafData :=
  w392226 k p I m (w827359 m)

theorem w338057 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (m : ℕ) : w460834 k p I m = w392226 k p I m (w827359 m) := rfl

def w239589 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → w196291 I m →
    ∀ s : ℕ, w392226 k p I m (s + 1) ≤ w392226 k p I m s

def w533423 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → w196291 I m →
    ∀ s t : ℕ, w392226 k p I m s * w392226 k p I m t ≤ w392226 k p I m (s + t)

def w439715 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → w196291 I m →
    ∀ s : ℕ, w589244 k p (w392226 k p I m (s + 1)) = w392226 k p I m s

def w140474 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → w196291 I m →
    ∀ s : ℕ, 1 ≤ s →
      w636749 k p (s - 1) (w392226 k p I m s) =
        w636749 k p (m - 1) I

def w473713 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → w196291 I m →
    ∀ s : ℕ, 1 ≤ s →
      w636749 k p (s - 1) (w392226 k p I m s) *
          w589244 k p (w392226 k p I m s) ≤ w392226 k p I m s

def w657123 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → w196291 I m →
    ∀ r t : ℕ, (m - 1) * w495496 m ≤ t →
      w392226 k p I m (r * w495496 m) * w392226 k p I m t =
        w392226 k p I m (r * w495496 m + t)

def w480867 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → w196291 I m →
    ∀ r : ℕ, m - 1 ≤ r → ∀ j : ℕ, 1 ≤ j →
      w392226 k p I m (r * w495496 m) ^ j = w392226 k p I m (j * (r * w495496 m))

def w146369 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → w196291 I m →
    ∀ r : ℕ, m - 1 ≤ r → ∀ i : ℕ, i < r * w495496 m →
      w636749 k p i (w392226 k p I m (r * w495496 m)) ^ (r * w495496 m) ≤
        w392226 k p I m (r * w495496 m) ^ (r * w495496 m - i)

def w171594 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → w196291 I m →
    ∀ s : ℕ, 1 ≤ s →
      w185976 (w392226 k p I m s) s = w185976 I m ∧ w768882 (w392226 k p I m s) s

theorem w171594.apply (h : w171594.{u}) (k : Type u) [Field k]
    [CharZero k] [IsNoetherianRing k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ)
    (hm : 1 ≤ m) (hmax : w196291 I m) (s : ℕ) (hs : 1 ≤ s) :
    w185976 (w392226 k p I m s) s = w185976 I m ∧ w768882 (w392226 k p I m s) s :=
  h k X p I m hm hmax s hs

theorem w171594.w642858 (h : w171594.{u}) (k : Type u)
    [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m) (hmax : w196291 I m) (s : ℕ) (hs : 1 ≤ s) :
    w185976 (w392226 k p I m s) s = w185976 I m :=
  (h k X p I m hm hmax s hs).1

theorem w171594.w916535 (h : w171594.{u}) (k : Type u) [Field k]
    [CharZero k] [IsNoetherianRing k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ)
    (hm : 1 ≤ m) (hmax : w196291 I m) (s : ℕ) (hs : 1 ≤ s) :
    w768882 (w392226 k p I m s) s :=
  (h k X p I m hm hmax s hs).2

def w532712 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → w196291 I m →
    ∀ s : ℕ, 1 ≤ s → ∀ J : X.IdealSheafData, I ^ s ≤ J → J ≤ w392226 k p I m (m * s) →
      ∀ (E : List X.IdealSheafData) (d : w389887 X),
        (d.w817765 p I m E ↔ d.w817765 p J (m * s) E) ∧
        (d.w817765 p I m E → ∀ i : ℕ, i ≤ d.length →
          w185976 (d.w152738 J (m * s) i) (m * s) = w185976 (d.w152738 I m i) m)

def w256386 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → w196291 I m →
    ∀ (E : List X.IdealSheafData) (d : w389887 X),
      (d.w817765 p I m E ↔ d.w817765 p (w460834 k p I m) (w827359 m) E) ∧
      (d.w817765 p I m E → ∀ i : ℕ, i ≤ d.length →
        w185976 (d.w152738 (w460834 k p I m) (w827359 m) i) (w827359 m) =
          w185976 (d.w152738 I m i) m) ∧
      (w636749 k p (w827359 m - 1) (w460834 k p I m) *
          w589244 k p (w460834 k p I m) ≤ w460834 k p I m) ∧
      (∀ i : ℕ, i < w827359 m →
        w636749 k p i (w460834 k p I m) ^ w827359 m ≤
          w460834 k p I m ^ (w827359 m - i))

structure w028962 : Prop where
  w677282 : w256386.{u}
  w083098 : w239589.{u}
  w321189 : w533423.{u}
  w701586 : w439715.{u}
  w718269 : w140474.{u}
  w857127 : w473713.{u}
  w781348 : w657123.{u}
  w571108 : w480867.{u}
  w084917 : w146369.{u}
  w290880 : w171594.{u}
  w857941 : w532712.{u}

end w947660
