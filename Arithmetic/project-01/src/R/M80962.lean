import Mathlib
import R.M70167
import R.M26590

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace w947660

variable (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
  (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]

def w308203 (I : X.IdealSheafData) (m : ℕ) : Prop :=
  ∀ i < m, w636749 k p i I ^ m ≤ I ^ (m - i)

theorem w107791 (I : X.IdealSheafData) (m : ℕ) :
    w308203 k p I m ↔ ∀ i < m, w636749 k p i I ^ m ≤ I ^ (m - i) :=
  Iff.rfl

theorem w308203.v049081 {I : X.IdealSheafData} {m : ℕ} (h : w308203 k p I m)
    {i : ℕ} (hi : i < m) : w636749 k p i I ^ m ≤ I ^ (m - i) :=
  h i hi

theorem w238461 {I : X.IdealSheafData} {m : ℕ}
    (h : ∀ i < m, w636749 k p i I ^ m ≤ I ^ (m - i)) : w308203 k p I m :=
  h

theorem w324803 (I : X.IdealSheafData) : w308203 k p I 1 := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  have h : w636749 k p 0 I = I := w022924 k p I
  exact le_of_eq (by rw [h, Nat.sub_zero])

theorem w440248 (I : X.IdealSheafData) : w308203 k p I 0 := by
  intro i hi
  exact absurd hi (Nat.not_lt_zero i)

noncomputable def w054139 (I : X.IdealSheafData) (m : ℕ) : X.IdealSheafData :=
  w636749 k p (m - 1) I

@[simp] theorem w716219 (I : X.IdealSheafData) (m : ℕ) :
    w054139 k p I m = w636749 k p (m - 1) I :=
  rfl

theorem w217383 (I : X.IdealSheafData) : w054139 k p I 1 = I :=
  rfl

theorem w751085 (I : X.IdealSheafData) (m : ℕ) (U : X.affineOpens) :
    (w054139 k p I m).ideal U =
      @w307510 k _ _ _ (w574930 k p U.1) (m - 1) (I.ideal U) :=
  w573642 k p (m - 1) I U

theorem w614457 {I J : X.IdealSheafData} (m : ℕ) (h : I ≤ J) :
    w054139 k p I m ≤ w054139 k p J m :=
  w909625 k p (m - 1) h

theorem w469851 (I : X.IdealSheafData) (m : ℕ) : I ≤ w054139 k p I m :=
  w459735 k p (m - 1) I

def w829169 (I : X.IdealSheafData) (m : ℕ) : Prop :=
  w054139 k p I m * w589244 k p I ≤ I

theorem w414940 (I : X.IdealSheafData) (m : ℕ) :
    w829169 k p I m ↔ w054139 k p I m * w589244 k p I ≤ I :=
  Iff.rfl

theorem w829169.v904578 {I : X.IdealSheafData} {m : ℕ}
    (h : w829169 k p I m) : w054139 k p I m * w589244 k p I ≤ I :=
  h

theorem w580311 {I : X.IdealSheafData} {m : ℕ}
    (h : w054139 k p I m * w589244 k p I ≤ I) : w829169 k p I m :=
  h

end w947660
