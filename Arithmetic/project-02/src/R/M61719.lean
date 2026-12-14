import Mathlib
import R.M66304
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

def w896909 {S X : Scheme.{u}} (σ : S ⟶ X) (I : S.IdealSheafData) : X.IdealSheafData :=
  (I.subschemeι ≫ σ).ker

theorem w244024 {S X : Scheme.{u}} (f : S ⟶ X) (I : S.IdealSheafData) :
    I.map f = w896909 f I := rfl

theorem w725760 {W A B : Scheme.{u}} (g : W ⟶ A) (w : A ⟶ B) (I : W.IdealSheafData) :
    w896909 (g ≫ w) I = w896909 w (w896909 g I) := by
  simp only [← w244024, Scheme.IdealSheafData.map_comp]

theorem w630929 {S X : Scheme.{u}} (σ : S ⟶ X) (I : S.IdealSheafData) :
    w896909 σ I = (I.subschemeι ≫ σ).ker := rfl

def w129261.v472058 {X : Scheme.{u}} (B B' : w129261 X) : Prop :=
  B.length = B'.length ∧
    ∃ e : ∀ i : ℕ, i ≤ B.length → (B.v482225 i ≅ B'.v482225 i),
      ((e 0 (Nat.zero_le _)).hom ≫ B'.isoZero.hom = B.isoZero.hom) ∧
      (∀ i : ℕ, ∀ hi : i < B.length,
        (e (i + 1) hi).hom ≫ B'.w058096 i = B.w058096 i ≫ (e i hi.le).hom) ∧
      (∀ i : ℕ, ∀ hi : i < B.length,
        (B'.center i).comap (e i hi.le).hom = B.center i)

theorem w129261.w151141 {X : Scheme.{u}} (B : w129261 X) : B.v472058 B := by
  refine ⟨rfl, fun i _ => Iso.refl _, ?_, ?_, ?_⟩ <;> simp

def w989619 {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    (B : w129261 X) (w175482 : w129261 S) : Prop :=
  w175482.length = B.length ∧
    ∃ σ : ∀ i : ℕ, i ≤ w175482.length → (w175482.v482225 i ⟶ B.v482225 i),
      (∀ i : ℕ, ∀ hi : i ≤ w175482.length, IsClosedImmersion (σ i hi)) ∧
      (σ 0 (Nat.zero_le _) ≫ B.isoZero.hom = w175482.isoZero.hom ≫ j) ∧
      (∀ i : ℕ, ∀ hi : i < w175482.length,
        σ (i + 1) hi ≫ B.w058096 i = w175482.w058096 i ≫ σ i hi.le) ∧
      (∀ i : ℕ, ∀ hi : i < w175482.length,
        w175482.center i = (B.center i).comap (σ i hi.le)) ∧
      (∀ i : ℕ, ∀ hi : i < w175482.length,
        (σ (i + 1) hi).ker =
          w138317 (B.w058096 i) (B.center i) (σ i hi.le).ker)

def w974216 {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    (w175482 : w129261 S) (B : w129261 X) : Prop :=
  w175482.length = B.length ∧
    ∃ σ : ∀ i : ℕ, i ≤ w175482.length → (w175482.v482225 i ⟶ B.v482225 i),
      (∀ i : ℕ, ∀ hi : i ≤ w175482.length, IsClosedImmersion (σ i hi)) ∧
      (σ 0 (Nat.zero_le _) ≫ B.isoZero.hom = w175482.isoZero.hom ≫ j) ∧
      (∀ i : ℕ, ∀ hi : i < w175482.length,
        σ (i + 1) hi ≫ B.w058096 i = w175482.w058096 i ≫ σ i hi.le) ∧
      (∀ i : ℕ, ∀ hi : i < w175482.length,
        B.center i = w896909 (σ i hi.le) (w175482.center i)) ∧
      (∀ i : ℕ, ∀ hi : i < w175482.length,
        (σ (i + 1) hi).ker =
          w138317 (B.w058096 i) (B.center i) (σ i hi.le).ker)

theorem w974216.v563265 {S X : Scheme.{u}} {j : S ⟶ X} [IsClosedImmersion j]
    {w175482 : w129261 S} {B : w129261 X} (h : w974216 j w175482 B) :
    w175482.length = B.length := h.1

def w095652 {X' X : Scheme.{u}} (φ : X' ⟶ X)
    (B' : w129261 X') (B : w129261 X) : Prop :=
  B'.length = B.length ∧
    ∃ σ : ∀ i : ℕ, i ≤ B'.length → (B'.v482225 i ⟶ B.v482225 i),
      (σ 0 (Nat.zero_le _) ≫ B.isoZero.hom = B'.isoZero.hom ≫ φ) ∧
      (∀ i : ℕ, ∀ hi : i < B'.length,
        IsPullback (σ (i + 1) hi) (B'.w058096 i) (B.w058096 i) (σ i hi.le)) ∧
      (∀ i : ℕ, ∀ hi : i < B'.length,
        B'.center i = (B.center i).comap (σ i hi.le))

private def w595498 {X' X : Scheme.{u}} (g : X' ⟶ X) (t : w129261 X') (s : w129261 X)
    (i : ℕ) (w802658 : i = 0) : t.v482225 i ⟶ s.v482225 i :=
  eqToHom (congrArg t.v482225 w802658) ≫ t.isoZero.hom ≫ g ≫ s.isoZero.inv ≫
    eqToHom (congrArg s.v482225 w802658).symm

theorem w095652.w991559 {X' X : Scheme.{u}} (g : X' ⟶ X) (t : w129261 X')
    (s : w129261 X) (ht : t.length = 0) (hs : s.length = 0) :
    w095652 g t s := by
  refine ⟨ht.trans hs.symm,
    fun i hi => w595498 g t s i (Nat.eq_zero_of_le_zero (le_of_le_of_eq hi ht)),
    ?_, ?_, ?_⟩
  · simp [w595498]
  · intro i hi
    exact absurd (lt_of_lt_of_eq hi ht) (Nat.not_lt_zero i)
  · intro i hi
    exact absurd (lt_of_lt_of_eq hi ht) (Nat.not_lt_zero i)

theorem w095652.v563265 {X' X : Scheme.{u}} {φ : X' ⟶ X}
    {B' : w129261 X'} {B : w129261 X} (h : w095652 φ B' B) :
    B'.length = B.length := h.1

end w947660
