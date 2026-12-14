import Mathlib
import R.M94334
import R.M66304
import R.M97060
import R.M29553
import R.M88987
import R.M19847
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

open Classical in
noncomputable def v224228 {Y : Scheme.{u}} (A F : Y.IdealSheafData) (m : ℕ) : Y.IdealSheafData :=
  if h : ∃ B : Y.IdealSheafData, F ^ m * B = A then h.choose else ⊤

theorem w925659 {Y : Scheme.{u}} (A F : Y.IdealSheafData) (m : ℕ)
    (h : ∃ B : Y.IdealSheafData, F ^ m * B = A) : F ^ m * v224228 A F m = A := by
  have hx : v224228 A F m = h.choose := dif_pos h
  rw [hx]
  exact h.choose_spec

private theorem w732713 {X : Scheme.{u}} (E : List X.IdealSheafData) :
    E.map (fun D => D.comap (𝟙 X)) = E := by
  induction E with
  | nil => rfl
  | cons a t ih => simp [Scheme.IdealSheafData.comap_id]

@[simp]
theorem w102460 {X : Scheme.{u}} (Z : X.IdealSheafData) :
    w642662 (𝟙 X) Z = Z := by
  rw [w319826, Scheme.IdealSheafData.comap_id]

private def w111773 {X : Scheme.{u}} (Z : X.IdealSheafData) : ℕ → Scheme.{u}
  | 0 => X
  | (_ + 1) => w686946 Z

private def w936388 {X : Scheme.{u}} (Z : X.IdealSheafData) :
    ∀ i : ℕ, w111773 Z (i + 1) ⟶ w111773 Z i
  | 0 => w686946.proj Z
  | (_ + 1) => 𝟙 (w686946 Z)

private def w774987 {X : Scheme.{u}} (Z : X.IdealSheafData) :
    ∀ i : ℕ, (w111773 Z i).IdealSheafData
  | 0 => Z
  | (_ + 1) => ⊤

private def w146172 {X : Scheme.{u}} (Z : X.IdealSheafData) : ∀ i : ℕ, w111773 Z i ⟶ X
  | 0 => 𝟙 X
  | (_ + 1) => w686946.proj Z

private def w851025 {X : Scheme.{u}} (I Z : X.IdealSheafData) (m : ℕ) :
    ∀ i : ℕ, (w111773 Z i).IdealSheafData
  | 0 => I.comap (𝟙 X)
  | (_ + 1) => v224228 (I.comap (w686946.proj Z)) (Z.comap (w686946.proj Z)) m

private def w403445 {X : Scheme.{u}} (Z : X.IdealSheafData) (E : List X.IdealSheafData) :
    ∀ i : ℕ, List (w111773 Z i).IdealSheafData
  | 0 => E.map (fun D => D.comap (𝟙 X))
  | (_ + 1) =>
      E.map (w138317 (w686946.proj Z) Z) ++ [w642662 (w686946.proj Z) Z]

private theorem w624877 {X : Scheme.{u}} (Z : X.IdealSheafData) (i : ℕ) (hi : i < 1) :
    w718279 (w936388 Z i) (w774987 Z i) := by
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show w718279 (w686946.proj Z) Z
  exact w686946.w200027 Z

private def w721309 {X : Scheme.{u}} (Z : X.IdealSheafData) : w389887 X where
  length := 1
  obj := w111773 Z
  map := w936388 Z
  isoZero := Iso.refl X
  center := w774987 Z
  w422292 := fun i hi => w624877 Z i hi

private theorem w007647 {X : Scheme.{u}} (Z : X.IdealSheafData) (i : ℕ) :
    w146172 Z (i + 1) = w936388 Z i ≫ w146172 Z i := by
  cases i with
  | zero =>
      show w686946.proj Z = w686946.proj Z ≫ 𝟙 X
      exact (Category.comp_id _).symm
  | succ j =>
      show w686946.proj Z = 𝟙 (w686946 Z) ≫ w686946.proj Z
      exact (Category.id_comp _).symm

private theorem w026714 {X : Scheme.{u}} (I Z : X.IdealSheafData) (m : ℕ)
    (w472461 : (Z.support : Set ↥X) ⊆ w185976 I m) :
    ∀ i : ℕ, i < 1 →
      ((w774987 Z i).support : Set ↥(w111773 Z i)) ⊆ w185976 (w851025 I Z m i) m := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show (Z.support : Set ↥X) ⊆ w185976 (I.comap (𝟙 X)) m
  rw [Scheme.IdealSheafData.comap_id]
  exact w472461

private theorem w807274 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} (Z : X.IdealSheafData)
    (w387345 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p)) :
    ∀ i : ℕ, i < 1 →
      AlgebraicGeometry.Smooth ((w774987 Z i).subschemeι ≫ w146172 Z i ≫ p) := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show AlgebraicGeometry.Smooth (Z.subschemeι ≫ 𝟙 X ≫ p)
  rw [Category.id_comp]
  exact w387345

private theorem w877452 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (w937731 : w537593 p Z E) :
    ∀ i : ℕ, i < 1 →
      w537593 (w146172 Z i ≫ p) (w774987 Z i) (w403445 Z E i) := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show w537593 (𝟙 X ≫ p) Z (E.map (fun D => D.comap (𝟙 X)))
  rw [w732713 E, Category.id_comp]
  exact w937731

private theorem w356507 {X : Scheme.{u}} (I Z : X.IdealSheafData) (m : ℕ)
    (w157548 : ∃ B : (w686946 Z).IdealSheafData,
      (Z.comap (w686946.proj Z)) ^ m * B = I.comap (w686946.proj Z)) :
    ∀ i : ℕ, i < 1 →
      w642662 (w936388 Z i) (w774987 Z i) ^ m * w851025 I Z m (i + 1) =
        (w851025 I Z m i).comap (w936388 Z i) := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show w642662 (w686946.proj Z) Z ^ m *
      v224228 (I.comap (w686946.proj Z)) (Z.comap (w686946.proj Z)) m =
    (I.comap (𝟙 X)).comap (w686946.proj Z)
  rw [w319826, Scheme.IdealSheafData.comap_id]
  exact w925659 _ _ _ w157548

private theorem w163267 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    ∀ i : ℕ, i < 1 →
      w403445 Z E (i + 1) =
        (w403445 Z E i).map (w138317 (w936388 Z i) (w774987 Z i)) ++
          [w642662 (w936388 Z i) (w774987 Z i)] := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show E.map (w138317 (w686946.proj Z) Z) ++ [w642662 (w686946.proj Z) Z] =
      (E.map (fun D => D.comap (𝟙 X))).map (w138317 (w686946.proj Z) Z) ++
        [w642662 (w686946.proj Z) Z]
  rw [w732713 E]

namespace w519411

def w107147 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (Z : X.IdealSheafData)
    (w387345 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p))
    (w937731 : w537593 p Z E)
    (w472461 : (Z.support : Set ↥X) ⊆ w185976 I m)
    (w157548 : ∃ B : (w686946 Z).IdealSheafData,
      (Z.comap (w686946.proj Z)) ^ m * B = I.comap (w686946.proj Z)) :
    w519411 p I m E where
  tow389887 := w721309 Z
  proj := w146172 Z
  proj_zero := rfl
  w375097 := fun i => w007647 Z i
  ideal := w851025 I Z m
  boundary := w403445 Z E
  w263128 := rfl
  boundary_zero := rfl
  w425098 := w026714 I Z m w472461
  w402044 := w807274 Z w387345
  w164846 := w877452 Z E w937731
  w723795 := w356507 I Z m w157548
  w014886 := w163267 Z E

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {Z : X.IdealSheafData}
  (w387345 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p)) (w937731 : w537593 p Z E)
  (w472461 : (Z.support : Set ↥X) ⊆ w185976 I m)
  (w157548 : ∃ B : (w686946 Z).IdealSheafData,
    (Z.comap (w686946.proj Z)) ^ m * B = I.comap (w686946.proj Z))

@[simp]
theorem w251585 :
    (w107147 p I m E Z w387345 w937731 w472461 w157548).tow389887.length = 1 := rfl

@[simp]
theorem w874202 (i : ℕ) :
    (w107147 p I m E Z w387345 w937731 w472461 w157548).tow389887.obj (i + 1) = w686946 Z := rfl

theorem w378011 :
    (w107147 p I m E Z w387345 w937731 w472461 w157548).tow389887.obj 0 = X := rfl

theorem w025152 :
    (w107147 p I m E Z w387345 w937731 w472461 w157548).tow389887.map 0 = w686946.proj Z := rfl

theorem w480348 :
    (w107147 p I m E Z w387345 w937731 w472461 w157548).proj 1 = w686946.proj Z := rfl

theorem w132883 :
    (w107147 p I m E Z w387345 w937731 w472461 w157548).tow389887.center 0 = Z := rfl

theorem w772835 :
    (w107147 p I m E Z w387345 w937731 w472461 w157548).ideal 1 =
      v224228 (I.comap (w686946.proj Z)) (Z.comap (w686946.proj Z)) m := rfl

theorem w470760 :
    (w107147 p I m E Z w387345 w937731 w472461 w157548).boundary 1 =
      E.map (w138317 (w686946.proj Z) Z) ++ [w642662 (w686946.proj Z) Z] := rfl

end w519411

end w947660
