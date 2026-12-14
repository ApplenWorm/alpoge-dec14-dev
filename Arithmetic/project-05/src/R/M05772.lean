import Mathlib
import R.M09175
import R.M98547
import R.M19847
import R.M75610
import R.M31313
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace w947660

namespace w322038

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]
  (S : w322038 k Y w864074)

def w188871 : Prop :=
  ∀ i, i < S.v725453 → ∀ p : ↥(S.w917469 i),
    p ∈ (((S.w531818 i).support : TopologicalSpace.Closeds ↥(S.w917469 i)) :
        Set ↥(S.w917469 i)) →
      (S.w346166 i ≫ S.w362128).base p ∈
        ((w541461 w864074 : TopologicalSpace.Closeds ↥Y) : Set ↥Y)

def w327378 (j : ℕ) : S.w755321 j ⟶ Y :=
  Nat.rec (motive := fun j => S.w755321 j ⟶ Y) S.w674280.hom
    (fun j ih => S.v735209 j ≫ ih) j

@[simp] theorem w225614 : S.w327378 0 = S.w674280.hom := rfl

@[simp] theorem w061892 (j : ℕ) :
    S.w327378 (j + 1) = S.v735209 j ≫ S.w327378 j := rfl

theorem w864104 (h : S.w336351) (j : ℕ) :
    S.w327378 j = (S.w344573 h).w011900 j := by
  induction j with
  | zero =>
      show S.w674280.hom = (S.w344573 h).w011900 0
      rw [(S.w344573 h).w019596]
      rfl
  | succ j ih =>
      have hb : (S.w344573 h).w058096 j = S.v735209 j := S.w439709 j
      rw [w061892, ih, (S.w344573 h).w877406, hb]
      rfl

theorem w926733 (j : ℕ) :
    (coprod.inl : S.w917469 j ⟶ S.w755321 j) ≫ S.w327378 j =
      S.w346166 j ≫ S.w362128 := by
  induction j with
  | zero =>
      show (coprod.inl : S.w917469 0 ⟶ S.w755321 0) ≫ S.w674280.hom
          = 𝟙 (S.w917469 0) ≫ S.w362128
      rw [Category.id_comp, w760223]
  | succ j ih =>
      rw [w061892, ← Category.assoc, S.w431206 j, Category.assoc, ih,
        w018200, Category.assoc]

theorem w089607 (h : S.w336351)
    (hc : S.w575010 h) : S.w188871 := by
  intro i hi p hp
  have : AlgebraicGeometry.QuasiCompact (S.w531818 i).subschemeι := inferInstance
  have : AlgebraicGeometry.QuasiCompact
      ((S.w531818 i).subschemeι ≫ (coprod.inl : S.w917469 i ⟶ S.w755321 i)) :=
    inferInstance
  have hcomap : (S.w421159 i).comap (coprod.inl : S.w917469 i ⟶ S.w755321 i)
      = S.w531818 i := by
    have hk := w568833 (Y := S.w150375 i) (S.w531818 i).subschemeι
    rw [Scheme.IdealSheafData.ker_subschemeι] at hk
    exact hk
  have hp2 : p ∈ ((S.w421159 i).comap
      (coprod.inl : S.w917469 i ⟶ S.w755321 i)).support := by
    rw [hcomap]
    exact hp
  have hp3 : (coprod.inl : S.w917469 i ⟶ S.w755321 i).base p
      ∈ (S.w421159 i).support :=
    AlgebraicGeometry.Scheme.IdealSheafData.w987728.mp hp2
  have hmem := hc i hi _ hp3
  have e : (coprod.inl : S.w917469 i ⟶ S.w755321 i) ≫ (S.w344573 h).w011900 i
      = S.w346166 i ≫ S.w362128 := by
    rw [← S.w864104 h i]
    exact S.w926733 i
  have key : ((S.w344573 h).w011900 i).base
      ((coprod.inl : S.w917469 i ⟶ S.w755321 i).base p)
      = (S.w346166 i ≫ S.w362128).base p :=
    congrArg (fun g : S.w917469 i ⟶ Y => g.base p) e
  rw [← key]
  exact hmem

end w322038

end w947660

end
