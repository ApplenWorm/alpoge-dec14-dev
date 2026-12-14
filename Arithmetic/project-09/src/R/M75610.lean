import Mathlib
import R.M92452
import R.M09175
import R.M25534
import R.M89938
import R.M73586
import R.M30114
import R.M98547
import R.M97060
import R.M89764
import R.M88821
import R.M83389
import R.M17658
import R.M01475
import R.M19847
import R.M31313
import R.M57058
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace w947660

namespace w322038

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]
  (S : w322038 k Y w864074)

def w065347 (i : ℕ) : S.v538031 i ⟶ Spec (CommRingCat.of k) :=
  S.w481659.w011900 i ≫ S.w398194

@[simp] theorem w154857 (i : ℕ) :
    S.w065347 i = S.w481659.w011900 i ≫ S.w398194 := rfl

def v064836 (i : ℕ) : List (S.v538031 i).IdealSheafData := S.w047417.boundary i

theorem w698805 (i : ℕ) : S.v064836 i = S.w047417.boundary i := rfl

def w346166 (i : ℕ) : S.w917469 i ⟶ S.w917469 0 :=
  Nat.rec (motive := fun j => S.w917469 j ⟶ S.w917469 0) (𝟙 _)
    (fun j ih => S.w630109 j ≫ ih) i

@[simp] theorem w527903 : S.w346166 0 = 𝟙 (S.w917469 0) := rfl

@[simp] theorem w018200 (i : ℕ) :
    S.w346166 (i + 1) = S.w630109 i ≫ S.w346166 i := rfl

def w362128 : S.w917469 0 ⟶ Y :=
  (coprod.inl : S.w917469 0 ⟶ S.w755321 0) ≫ S.w674280.hom

theorem w760223 :
    S.w362128 = (coprod.inl : S.w917469 0 ⟶ S.w755321 0) ≫ S.w674280.hom := rfl

theorem w105698 : S.w362128 ≫ w864074 = S.w440371 0 ≫ S.w065347 0 := by
  have w246726 : S.emb ≫ S.w398194 = w864074 := S.w095243
  have hz : S.w481659.w011900 0 = S.w481659.isoZero.hom :=
    w129261.w019596 S.w481659
  have hspec := S.w854631
  calc S.w362128 ≫ w864074
      = (coprod.inl : S.w917469 0 ⟶ S.w755321 0) ≫ S.w674280.hom ≫ w864074 := by
        rw [w760223, Category.assoc]
    _ = ((coprod.inl : S.w917469 0 ⟶ S.w755321 0) ≫ S.w674280.hom ≫
          (S.emb ≫ S.w481659.isoZero.inv)) ≫
          (S.w481659.isoZero.hom ≫ S.w398194) := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc, w246726]
    _ = S.w440371 0 ≫ S.w065347 0 := by
        rw [hspec, w154857, hz]

def w463566 (i : ℕ) : S.w461403 i ⟶ Y :=
  S.w715223 i ≫ S.w346166 i ≫ S.w362128

theorem w958157 (i : ℕ) :
    S.w463566 i = S.w715223 i ≫ S.w346166 i ≫ S.w362128 := rfl

def w163975 : Prop := S.w673570 S.v725453 = ⊤

def w291389 : Prop :=
  ∀ i, i < S.v725453 →
    AlgebraicGeometry.Smooth (S.w715223 i ≫ S.w440371 i ≫ S.w065347 i)

def w301693 : Prop :=
  ∀ i, i < S.v725453 →
    Dense ((S.w463566 i).base ⁻¹' (w864074.smoothLocus : Set ↥Y))

def w575010 (h : S.w336351) : Prop :=
  (S.w344573 h).w602982 ((w541461 w864074 : TopologicalSpace.Closeds ↥Y) : Set ↥Y)

def w831408 : Prop :=
  ∀ i, i < S.v725453 →
    ∃ (T : (S.w558126 i).subscheme.Opens),
      IsClosed ((T : Set ↥((S.w558126 i).subscheme))) ∧
      ∃ e : S.w461403 i ≅ T.toScheme,
        e.hom ≫ T.ι ≫ (S.w558126 i).subschemeι = S.w715223 i ≫ S.w440371 i

def w368249 : Prop :=
  ∀ i, i < S.v725453 → ∀ (j : ℕ) (hj : j < (S.v064836 i).length),
    ∀ C ∈ irreducibleComponents ↥(S.w461403 i),
      ¬ ((S.w715223 i ≫ S.w440371 i).base '' C ⊆
        ((((S.v064836 i).get ⟨j, hj⟩).support : TopologicalSpace.Closeds ↥(S.v538031 i)) :
          Set ↥(S.v538031 i)))

def w008436 : Prop :=
  ∀ i, i < S.v725453 →
    (S.w463566 i).base ⁻¹' ((w541461 w864074 : TopologicalSpace.Closeds ↥Y) : Set ↥Y) =
      (S.w715223 i ≫ S.w440371 i).base ⁻¹'
        (⋃ D ∈ S.v064836 i,
          ((D.support : TopologicalSpace.Closeds ↥(S.v538031 i)) : Set ↥(S.v538031 i)))

def w765566 : Prop :=
  ∀ i, i < S.v725453 → w537593 (S.w065347 i) (S.w558126 i) (S.v064836 i)

def w199753 : Prop :=
  ∀ i, i ≤ S.v725453 → AlgebraicGeometry.Smooth (S.w065347 i)

def w997968 : Prop :=
  ∀ i, i ≤ S.v725453 → w059955 (S.w065347 i) (S.v064836 i)

theorem w777576 (h : S.w336351) (j : ℕ) :
    (coprod.inl : S.w917469 j ⟶ S.w755321 j) ≫ (S.w344573 h).w011900 j =
      S.w346166 j ≫ S.w362128 := by
  induction j with
  | zero =>
    have h0 : (S.w344573 h).w011900 0 = S.w674280.hom :=
      w129261.w019596 (S.w344573 h)
    rw [h0, S.w527903, Category.id_comp, S.w760223]
  | succ j ih =>
    have w127870 : (S.w344573 h).v105279 (Nat.le_succ j) = S.v735209 j := by
      rw [w129261.w699918]
      exact S.w439709 j
    have hd := (S.w344573 h).w258410 (Nat.le_succ j)
    rw [w127870] at hd
    have e1 : (coprod.inl : S.w917469 (j + 1) ⟶ S.w755321 (j + 1)) ≫
          (S.w344573 h).w011900 (j + 1)
        = ((coprod.inl : S.w917469 (j + 1) ⟶ S.w755321 (j + 1)) ≫ S.v735209 j)
            ≫ (S.w344573 h).w011900 j :=
      ((Category.assoc (coprod.inl : S.w917469 (j + 1) ⟶ S.w755321 (j + 1))
            (S.v735209 j) ((S.w344573 h).w011900 j)).trans
        (congrArg (fun f : S.w755321 (j + 1) ⟶ Y =>
          (coprod.inl : S.w917469 (j + 1) ⟶ S.w755321 (j + 1)) ≫ f) hd)).symm
    have e2 : ((coprod.inl : S.w917469 (j + 1) ⟶ S.w755321 (j + 1)) ≫ S.v735209 j)
            ≫ (S.w344573 h).w011900 j
        = (S.w630109 j ≫ (coprod.inl : S.w917469 j ⟶ S.w755321 j))
            ≫ (S.w344573 h).w011900 j :=
      congrArg (fun g : S.w917469 (j + 1) ⟶ S.w755321 j =>
        g ≫ (S.w344573 h).w011900 j) (S.w431206 j)
    have w694113 : (S.w630109 j ≫ (coprod.inl : S.w917469 j ⟶ S.w755321 j))
                 ≫ (S.w344573 h).w011900 j
        = S.w630109 j ≫ ((coprod.inl : S.w917469 j ⟶ S.w755321 j)
            ≫ (S.w344573 h).w011900 j) :=
      Category.assoc _ _ _
    have w033666 : S.w630109 j ≫ ((coprod.inl : S.w917469 j ⟶ S.w755321 j)
                 ≫ (S.w344573 h).w011900 j)
        = S.w630109 j ≫ (S.w346166 j ≫ S.w362128) :=
      congrArg (fun g : S.w917469 j ⟶ Y => S.w630109 j ≫ g) ih
    have w574061 : S.w630109 j ≫ (S.w346166 j ≫ S.w362128)
        = S.w346166 (j + 1) ≫ S.w362128 := by
      rw [S.w018200 j, Category.assoc]
    exact e1.trans (e2.trans (w694113.trans (w033666.trans w574061)))

end w322038

def w525470 (A : w940945.{u}) (w246726 : w975425.{u})
    (w937731 : w544082.{u}) (w387345 : w650846.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (w322038.w657387 A w246726 w937731 w387345 k Y w864074).w163975

def w468459 (A : w940945.{u}) (w246726 : w975425.{u})
    (w937731 : w544082.{u}) (w387345 : w650846.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (w322038.w657387 A w246726 w937731 w387345 k Y w864074).w291389

def w636871 (A : w940945.{u}) (w246726 : w975425.{u})
    (w937731 : w544082.{u}) (w387345 : w650846.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (w322038.w657387 A w246726 w937731 w387345 k Y w864074).w301693

def w111725 (A : w940945.{u}) (w246726 : w975425.{u})
    (w937731 : w544082.{u}) (w387345 : w650846.{u})
    (w663913 : w650310 A w246726 w937731 w387345) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (w322038.w657387 A w246726 w937731 w387345 k Y w864074).w575010 (w663913 k Y w864074)

def w308387 (A : w940945.{u}) (w246726 : w975425.{u})
    (w937731 : w544082.{u}) (w387345 : w650846.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (w322038.w657387 A w246726 w937731 w387345 k Y w864074).w831408

def w049527 (A : w940945.{u}) (w246726 : w975425.{u})
    (w937731 : w544082.{u}) (w387345 : w650846.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (w322038.w657387 A w246726 w937731 w387345 k Y w864074).w368249

def w276015 (A : w940945.{u}) (w246726 : w975425.{u})
    (w937731 : w544082.{u}) (w387345 : w650846.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (w322038.w657387 A w246726 w937731 w387345 k Y w864074).w008436

def w871517 (A : w940945.{u}) (w246726 : w975425.{u})
    (w937731 : w544082.{u}) (w387345 : w650846.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (w322038.w657387 A w246726 w937731 w387345 k Y w864074).w765566

def w426672 (A : w940945.{u}) (w246726 : w975425.{u})
    (w937731 : w544082.{u}) (w387345 : w650846.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (w322038.w657387 A w246726 w937731 w387345 k Y w864074).w199753

def w804683 (A : w940945.{u}) (w246726 : w975425.{u})
    (w937731 : w544082.{u}) (w387345 : w650846.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (w322038.w657387 A w246726 w937731 w387345 k Y w864074).w997968

private theorem w601915 {Z : Scheme.{u}} (f : (⊥_ Scheme.{u}) ⟶ Z) :
    AlgebraicGeometry.Smooth f := by
  have hf : f = initial.to Z := initial.hom_ext _ _
  rw [hf]
  infer_instance

private theorem w428975 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (W : Set ↥C) :
    (f ≫ g).base ⁻¹' W = f.base ⁻¹' (g.base ⁻¹' W) := by
  ext x
  simp

private theorem w222956 {α : Type u} [TopologicalSpace α] [IsEmpty α]
    (T : Set α) : Dense T := fun x => isEmptyElim x

private theorem w546467 {X : Scheme.{u}} (hX : IsEmpty ↥X)
    (D : X.IdealSheafData) : w628910 D := fun x => (hX.false x).elim

private theorem w680389 {X Z : Scheme.{u}} {f g : X ⟶ Z} (h : f = g)
    (hg : AlgebraicGeometry.Smooth g) : AlgebraicGeometry.Smooth f := by
  rw [h]
  exact hg

private theorem w809004 {X Z : Scheme.{u}} {f g : X ⟶ Z} (h : f = g) (W : Set ↥Z)
    (hg : Dense (g.base ⁻¹' W)) : Dense (f.base ⁻¹' W) := by
  rw [h]
  exact hg

private theorem w351867 {X Z : Scheme.{u}} {f g : X ⟶ Z} (h : f = g)
    (W : TopologicalSpace.Closeds ↥Z) (hg : w628910 (w186931 g W)) :
    w628910 (w186931 f W) := by
  rw [h]
  exact hg

private theorem w578902 {A B : Scheme.{u}} (T : Set ↥(A ⨿ B))
    (hA : Dense ((coprod.inl : A ⟶ A ⨿ B).base ⁻¹' T))
    (hB : Dense ((coprod.inr : B ⟶ A ⨿ B).base ⁻¹' T)) : Dense T := by
  rw [dense_iff_inter_open]
  intro U hU w713276
  obtain ⟨z, hz⟩ := w713276
  by_cases w147078 : z ∈ Set.range ⇑(coprod.inl : A ⟶ A ⨿ B).base
  · obtain ⟨a, ha⟩ := w147078
    have hopen : IsOpen ((coprod.inl : A ⟶ A ⨿ B).base ⁻¹' U) :=
      hU.preimage (Scheme.Hom.continuous _)
    have hne2 : ((coprod.inl : A ⟶ A ⨿ B).base ⁻¹' U).Nonempty := by
      refine ⟨a, ?_⟩
      rw [Set.mem_preimage, ha]
      exact hz
    obtain ⟨x, hxU, w254762⟩ := (dense_iff_inter_open.mp hA) _ hopen hne2
    exact ⟨(coprod.inl : A ⟶ A ⨿ B).base x, hxU, w254762⟩
  · have hzr : z ∈ Set.range ⇑(coprod.inr : B ⟶ A ⨿ B).base := by
      rw [w117945]
      exact w147078
    obtain ⟨b, hb⟩ := hzr
    have hopen : IsOpen ((coprod.inr : B ⟶ A ⨿ B).base ⁻¹' U) :=
      hU.preimage (Scheme.Hom.continuous _)
    have hne2 : ((coprod.inr : B ⟶ A ⨿ B).base ⁻¹' U).Nonempty := by
      refine ⟨b, ?_⟩
      rw [Set.mem_preimage, hb]
      exact hz
    obtain ⟨x, hxU, w254762⟩ := (dense_iff_inter_open.mp hB) _ hopen hne2
    exact ⟨(coprod.inr : B ⟶ A ⨿ B).base x, hxU, w254762⟩

private theorem w265104 {A B Z : Scheme.{u}} (g : A ⨿ B ⟶ Z) (W : Set ↥Z)
    (hA : Dense (((coprod.inl : A ⟶ A ⨿ B) ≫ g).base ⁻¹' W))
    (hB : Dense (((coprod.inr : B ⟶ A ⨿ B) ≫ g).base ⁻¹' W)) :
    Dense (g.base ⁻¹' W) := by
  refine w578902 _ ?_ ?_
  · rwa [w428975] at hA
  · rwa [w428975] at hB

private theorem w651295 {P Q Z : Scheme.{u}} (a : P ⟶ Z) (b : Q ⟶ Z)
    (W : Set ↥Z) (ha : Dense (a.base ⁻¹' W)) (hb : Dense (b.base ⁻¹' W)) :
    Dense ((coprod.desc a b).base ⁻¹' W) := by
  refine w265104 (coprod.desc a b) W ?_ ?_
  · rw [coprod.inl_desc]
    exact ha
  · rw [coprod.inr_desc]
    exact hb

private theorem w863618 {P Q Z : Scheme.{u}} (a : P ⟶ Z) (b : Q ⟶ Z)
    (W : TopologicalSpace.Closeds ↥Z)
    (ha : w628910 (w186931 a W)) (hb : w628910 (w186931 b W)) :
    w628910 (w186931 (coprod.desc a b) W) := by
  refine w628910.w464048 (coprod.desc a b) W ?_ ?_
  · rw [coprod.inl_desc]
    exact ha
  · rw [coprod.inr_desc]
    exact hb

private theorem w067649 {A P Z : Scheme.{u}} (g : A ⨿ P ⟶ Z) (hA : IsEmpty ↥A)
    (hP : AlgebraicGeometry.Smooth ((coprod.inr : P ⟶ A ⨿ P) ≫ g)) :
    AlgebraicGeometry.Smooth g := by
  have hdesc : coprod.desc ((coprod.inl : A ⟶ A ⨿ P) ≫ g)
      ((coprod.inr : P ⟶ A ⨿ P) ≫ g) = g :=
    coprod.hom_ext (by rw [coprod.inl_desc]) (by rw [coprod.inr_desc])
  have hA' : AlgebraicGeometry.Smooth ((coprod.inl : A ⟶ A ⨿ P) ≫ g) := by
    have := hA
    exact w230380 _
  exact w680389 hdesc.symm (w310599 _ _ hA' hP)

private theorem w109602 {A P Z : Scheme.{u}} (g : A ⨿ P ⟶ Z) (W : Set ↥Z)
    (hA : IsEmpty ↥A)
    (hP : Dense (((coprod.inr : P ⟶ A ⨿ P) ≫ g).base ⁻¹' W)) : Dense (g.base ⁻¹' W) := by
  have := hA
  exact w265104 g W (w222956 _) hP

private theorem w526325 {A P Z : Scheme.{u}} (g : A ⨿ P ⟶ Z)
    (W : TopologicalSpace.Closeds ↥Z) (hA : IsEmpty ↥A)
    (hP : w628910 (w186931 ((coprod.inr : P ⟶ A ⨿ P) ≫ g) W)) :
    w628910 (w186931 g W) :=
  w628910.w464048 g W (w546467 hA _) hP

private theorem w309970 {X₁ X₂ Z W : Scheme.{u}} (e : X₁ = X₂) (g : X₂ ⟶ Z)
    (p : Z ⟶ W) (hg : AlgebraicGeometry.Smooth (g ≫ p)) :
    AlgebraicGeometry.Smooth ((eqToHom e ≫ g) ≫ p) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact hg

private theorem w905780 {X₁ X₂ Z : Scheme.{u}} (e : X₁ = X₂) (g : X₂ ⟶ Z)
    (hg : AlgebraicGeometry.IsProper g) : AlgebraicGeometry.IsProper (eqToHom e ≫ g) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact hg

private theorem w651590 {X₁ X₂ Z : Scheme.{u}} (e : X₁ = X₂) (g : X₂ ⟶ Z)
    (W : Set ↥Z) (hg : Dense (g.base ⁻¹' W)) : Dense ((eqToHom e ≫ g).base ⁻¹' W) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact hg

private theorem w446433 {X₁ X₂ Z : Scheme.{u}} (e : X₁ = X₂)
    (g : X₂ ⟶ Z) (W : TopologicalSpace.Closeds ↥Z) (hg : w628910 (w186931 g W)) :
    w628910 (w186931 (eqToHom e ≫ g) W) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact hg

private theorem w931315 {α β : Type u} [TopologicalSpace α]
    [TopologicalSpace β] (f : α → β) (g : β → α) (hf : Continuous f) (hg : Continuous g)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y)
    {C : Set β} (hC : C ∈ irreducibleComponents β) :
    g '' C ∈ irreducibleComponents α := by
  obtain ⟨hirr, hmax⟩ := hC
  refine ⟨hirr.image g hg.continuousOn, ?_⟩
  intro b hb hsub
  have hb' : IsIrreducible (f '' b) := hb.image f hf.continuousOn
  have w535141 : C ⊆ f '' b := by
    intro y hy
    exact ⟨g y, hsub ⟨y, hy, rfl⟩, hfg y⟩
  have w098429 := hmax hb' w535141
  intro x hx
  exact ⟨f x, w098429 ⟨x, hx, rfl⟩, hgf x⟩

private theorem w669112 {X : Scheme.{u}} (L : List X.IdealSheafData) :
    ((L.prod.support : TopologicalSpace.Closeds ↥X) : Set ↥X)
      = ⋃ D ∈ L, ((D.support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
  induction L with
  | nil =>
      rw [w935319]
      simp [AlgebraicGeometry.Scheme.IdealSheafData.support_top]
  | cons D E ih =>
      rw [w059999]
      simp [AlgebraicGeometry.Scheme.IdealSheafData.support_mul, ih]

private theorem w671144 {X Z : Scheme.{u}} (f : X ⟶ Z) (I : Z.IdealSheafData) :
    (((I.comap f).support : TopologicalSpace.Closeds ↥X) : Set ↥X)
      = f.base ⁻¹' ((I.support : TopologicalSpace.Closeds ↥Z) : Set ↥Z) := by
  simp [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]

private theorem w700002 (w240785 : w112257.{u}) {X : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian X] (s : w129261 X) :
    ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsProper (s.w011900 i) := by
  intro i
  induction i with
  | zero =>
      intro _
      rw [w129261.w019596 s]
      infer_instance
  | succ n ih =>
      intro hn
      have hlt : n < s.length := hn
      have : AlgebraicGeometry.IsNoetherian (s.v482225 n) :=
        w972076 s n (le_of_lt hlt)
      have : AlgebraicGeometry.IsProper (s.w011900 n) := ih (le_of_lt hlt)
      have : AlgebraicGeometry.IsProper (s.w058096 n) :=
        w240785 _ _ _ _ (s.w836267 n hlt)
      have h1 : s.w058096 n ≫ s.w011900 n = s.w011900 (n + 1) := by
        rw [w129261.w576399]
        exact s.w258410 (Nat.le_succ n)
      rw [← h1]
      infer_instance

private theorem w859994 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {w864074 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType w864074] (S : w322038 k Y w864074) :
    ∀ i : ℕ, S.w346166 i ≫ S.w440371 0 ≫ S.w065347 0 = S.w440371 i ≫ S.w065347 i := by
  intro i
  induction i with
  | zero => rw [S.w527903, Category.id_comp]
  | succ j ih =>
      have h2 : S.w034668 j ≫ S.w481659.w011900 j = S.w481659.w011900 (j + 1) := by
        rw [show S.w034668 j = S.w481659.w058096 j from rfl, w129261.w576399]
        exact S.w481659.w258410 (Nat.le_succ j)
      have h1 : S.w034668 j ≫ S.w065347 j = S.w065347 (j + 1) := by
        rw [S.w154857 j, S.w154857 (j + 1), ← Category.assoc, h2]
      calc S.w346166 (j + 1) ≫ S.w440371 0 ≫ S.w065347 0
          = S.w630109 j ≫ (S.w346166 j ≫ S.w440371 0 ≫ S.w065347 0) := by
            rw [S.w018200 j, Category.assoc]
        _ = S.w630109 j ≫ S.w440371 j ≫ S.w065347 j := by rw [ih]
        _ = (S.w630109 j ≫ S.w440371 j) ≫ S.w065347 j := by rw [Category.assoc]
        _ = (S.w440371 (j + 1) ≫ S.w034668 j) ≫ S.w065347 j := by rw [S.w744473]
        _ = S.w440371 (j + 1) ≫ (S.w034668 j ≫ S.w065347 j) := by rw [Category.assoc]
        _ = S.w440371 (j + 1) ≫ S.w065347 (j + 1) := by rw [h1]

private theorem w528069 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {w864074 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType w864074] (S : w322038 k Y w864074) (i : ℕ) :
    S.w463566 i ≫ w864074 = S.w715223 i ≫ S.w440371 i ≫ S.w065347 i := by
  rw [S.w958157 i, Category.assoc, Category.assoc, S.w105698,
    w859994 S i]

private theorem w075675 {A₁ A₀ P Q Z : Scheme.{u}} (φ : Q ⟶ A₀)
    (τ : (A₁ ⨿ (P ⨿ Q)) ⟶ (A₀ ⨿ P)) (u : (A₁ ⨿ (P ⨿ Q)) ⟶ Z) (v : (A₀ ⨿ P) ⟶ Z)
    (w : Q ⟶ Z)
    (hτ : (coprod.inr : (P ⨿ Q) ⟶ (A₁ ⨿ (P ⨿ Q))) ≫ τ
        = coprod.desc (coprod.inr : P ⟶ (A₀ ⨿ P)) (φ ≫ (coprod.inl : A₀ ⟶ (A₀ ⨿ P))))
    (w573381 : τ ≫ v = u)
    (hw : φ ≫ ((coprod.inl : A₀ ⟶ (A₀ ⨿ P)) ≫ v) = w) :
    (coprod.inr : (P ⨿ Q) ⟶ (A₁ ⨿ (P ⨿ Q))) ≫ u
      = coprod.desc ((coprod.inr : P ⟶ (A₀ ⨿ P)) ≫ v) w := by
  rw [← hw, ← w573381, ← Category.assoc (coprod.inr : (P ⨿ Q) ⟶ (A₁ ⨿ (P ⨿ Q))) τ v, hτ]
  apply coprod.hom_ext <;> simp

private theorem w990820 {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {w864074 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType w864074] [AlgebraicGeometry.QuasiCompact w864074]
    (S : w322038 k Y w864074)
    (w728486 : S.w831408) (w677780 : S.w368249)
    (w724807 : S.w008436) (w006250 : S.w765566) (w981115 : S.w997968)
    (w605623 : S.w199753) (w350897 : w100512.{u})
    (i : ℕ) (hi : i < S.v725453) :
    w628910 (w186931 (S.w463566 i) (w541461 w864074)) := by
  obtain ⟨T, w473840, e, he⟩ := w728486 i hi
  have : AlgebraicGeometry.Smooth (S.w065347 i) := w605623 i (le_of_lt hi)
  have w642795 : AlgebraicGeometry.IsOpenImmersion e.inv := inferInstance
  have hgf : ∀ x : ↥(S.w461403 i), e.inv.base (e.hom.base x) = x := by
    intro x
    simp
  have hfg : ∀ x : ↥(T.toScheme), e.hom.base (e.inv.base x) = x := by
    intro x
    simp
  have w536100 : e.inv ≫ (S.w715223 i ≫ S.w440371 i) = T.ι ≫ (S.w558126 i).subschemeι := by
    rw [← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  have hbase : ∀ x : ↥(T.toScheme),
      (S.w715223 i ≫ S.w440371 i).base (e.inv.base x)
        = (T.ι ≫ (S.w558126 i).subschemeι).base x := by
    intro x
    have hh := congrArg (fun f : T.toScheme ⟶ S.v538031 i => f.base x) w536100
    simpa using hh
  have w500537 : ∀ D ∈ S.v064836 i, ∀ C ∈ irreducibleComponents ↥(T.toScheme),
      ¬ ((T.ι ≫ (S.w558126 i).subschemeι).base '' C ⊆
        ((D.support : TopologicalSpace.Closeds ↥(S.v538031 i)) : Set ↥(S.v538031 i))) := by
    intro D hD C hC hsub
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hD
    have hC' : e.inv.base '' C ∈ irreducibleComponents ↥(S.w461403 i) :=
      w931315 e.hom.base e.inv.base
        (Scheme.Hom.continuous _) (Scheme.Hom.continuous _) hgf hfg hC
    have w102701 : (S.w715223 i ≫ S.w440371 i).base '' (e.inv.base '' C)
        = (T.ι ≫ (S.w558126 i).subschemeι).base '' C := by
      rw [Set.image_image]
      exact Set.image_congr (fun x _ => hbase x)
    have hoff := w677780 i hi j hj (e.inv.base '' C) hC'
    rw [List.get_eq_getElem] at hoff
    exact hoff (by rw [w102701]; exact hsub)
  have w330791 := w350897 k (S.v538031 i) (S.w065347 i) (S.v064836 i) (S.w558126 i)
      (w981115 i (le_of_lt hi)) (w006250 i hi) T w473840 w500537
  have hpre : ∀ W : Set ↥(S.v538031 i),
      (T.ι ≫ (S.w558126 i).subschemeι).base ⁻¹' W
        = e.inv.base ⁻¹' ((S.w715223 i ≫ S.w440371 i).base ⁻¹' W) := by
    intro W
    ext x
    simp only [Set.mem_preimage]
    rw [← hbase x]
  have w295329 : (((((S.v064836 i).prod.comap
        (T.ι ≫ (S.w558126 i).subschemeι)).support) :
          TopologicalSpace.Closeds ↥(T.toScheme)) : Set ↥(T.toScheme))
      = (T.ι ≫ (S.w558126 i).subschemeι).base ⁻¹'
        (⋃ D ∈ S.v064836 i,
          ((D.support : TopologicalSpace.Closeds ↥(S.v538031 i)) : Set ↥(S.v538031 i))) := by
    rw [w671144, w669112]
  have hrp : w186931 (e.inv ≫ S.w463566 i) (w541461 w864074)
      = ((S.v064836 i).prod.comap (T.ι ≫ (S.w558126 i).subschemeι)).radical := by
    refine w852578 _ _ _ ?_
    rw [w295329, hpre, ← w724807 i hi, w428975]
  refine w628910.w103356 (w186931 (S.w463566 i) (w541461 w864074))
      (fun _ : Unit => T.toScheme) (fun _ => e.inv) (fun _ => w642795) ?_ ?_
  · intro x
    exact ⟨(), e.hom.base x, hgf x⟩
  · intro _
    rw [w682919 e.inv (S.w463566 i) (w541461 w864074), hrp]
    exact w330791

private theorem w536783 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {w864074 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType w864074] (S : w322038 k Y w864074)
    (G : ∀ j, S.w150375 j ⟶ Y)
    (hG : ∀ j, G (j + 1) = coprod.desc (G j) (S.w463566 j))
    (w627014 : S.w291389) :
    ∀ j, j ≤ S.v725453 → AlgebraicGeometry.Smooth (G j ≫ w864074) := by
  intro j
  induction j with
  | zero =>
      intro _
      exact w601915 (G 0 ≫ w864074)
  | succ j ih =>
      intro hj
      have hj' : j < S.v725453 := hj
      have e1 : G (j + 1) ≫ w864074
          = coprod.desc (G j ≫ w864074) (S.w463566 j ≫ w864074) :=
        (congrArg (fun t : S.w150375 (j + 1) ⟶ Y => t ≫ w864074) (hG j)).trans
          (coprod.desc_comp w864074 (G j) (S.w463566 j))
      refine w680389 e1 ?_
      refine w310599 _ _ (ih (le_of_lt hj')) ?_
      exact w680389 (w528069 S j) (w627014 j hj')

private theorem w972004 {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {w864074 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType w864074] (S : w322038 k Y w864074)
    (G : ∀ j, S.w150375 j ⟶ Y)
    (hG : ∀ j, G (j + 1) = coprod.desc (G j) (S.w463566 j))
    (w167755 : S.w301693) :
    ∀ j, j ≤ S.v725453 → Dense ((G j).base ⁻¹' (w864074.smoothLocus : Set ↥Y)) := by
  intro j
  induction j with
  | zero =>
      intro _
      have : IsEmpty ↥(S.w150375 0) := (inferInstance : IsEmpty ↥(⊥_ Scheme.{u}))
      exact w222956 _
  | succ j ih =>
      intro hj
      have hj' : j < S.v725453 := hj
      refine w809004 (hG j) _ ?_
      exact w651295 _ _ _ (ih (le_of_lt hj')) (w167755 j hj')

private theorem w798619 {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {w864074 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType w864074] [AlgebraicGeometry.QuasiCompact w864074]
    (S : w322038 k Y w864074) (G : ∀ j, S.w150375 j ⟶ Y)
    (hG : ∀ j, G (j + 1) = coprod.desc (G j) (S.w463566 j))
    (w728486 : S.w831408) (w677780 : S.w368249)
    (w724807 : S.w008436) (w006250 : S.w765566) (w981115 : S.w997968)
    (w605623 : S.w199753) (w350897 : w100512.{u}) :
    ∀ j, j ≤ S.v725453 → w628910 (w186931 (G j) (w541461 w864074)) := by
  intro j
  induction j with
  | zero =>
      intro _
      exact w546467 (inferInstance : IsEmpty ↥(⊥_ Scheme.{u}))
        (w186931 (G 0) (w541461 w864074))
  | succ j ih =>
      intro hj
      have hj' : j < S.v725453 := hj
      refine w351867 (hG j) _ ?_
      exact w863618 _ _ _ (ih (le_of_lt hj'))
        (w990820 S w728486 w677780 w724807 w006250 w981115 w605623
          w350897 j hj')

private theorem w434248 {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {w864074 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType w864074] [AlgebraicGeometry.QuasiCompact w864074]
    (S : w322038 k Y w864074) (h : S.w336351)
    (w203598 : S.w163975) (w627014 : S.w291389) (w167755 : S.w301693)
    (w105267 : S.w575010 h) (w728486 : S.w831408)
    (w677780 : S.w368249) (w724807 : S.w008436)
    (w006250 : S.w765566) (w605623 : S.w199753) (w981115 : S.w997968)
    (w350897 : w100512.{u}) (w240785 : w112257.{u}) :
    w001512 k Y w864074 (S.w124268 h) := by
  have : IsNoetherianRing ↑(CommRingCat.of k) := inferInstanceAs (IsNoetherianRing k)
  have : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of k)) := inferInstance
  have : AlgebraicGeometry.IsNoetherian Y := w811734 w864074
  have w839783 : ∀ j : ℕ, S.v735209 j ≫ (S.w344573 h).w011900 j
      = (S.w344573 h).w011900 (j + 1) := by
    intro j
    have w127870 : (S.w344573 h).v105279 (Nat.le_succ j) = S.v735209 j := by
      rw [w129261.w699918]
      exact S.w439709 j
    have hd := (S.w344573 h).w258410 (Nat.le_succ j)
    rw [w127870] at hd
    exact hd
  have w608196 : ∀ j : ℕ, S.w715223 j ≫ ((coprod.inl : S.w917469 j ⟶ S.w755321 j) ≫
      (S.w344573 h).w011900 j) = S.w463566 j := by
    intro j
    rw [S.w777576 h j]
    exact (S.w958157 j).symm
  have w453590 : ∀ j : ℕ,
      ((coprod.inr : S.w150375 (j + 1) ⟶ S.w755321 (j + 1)) ≫
          (S.w344573 h).w011900 (j + 1))
        = coprod.desc ((coprod.inr : S.w150375 j ⟶ S.w755321 j) ≫
            (S.w344573 h).w011900 j) (S.w463566 j) := fun j =>
    w075675 (S.w715223 j) (S.v735209 j) ((S.w344573 h).w011900 (j + 1))
      ((S.w344573 h).w011900 j) (S.w463566 j) (coprod.inr_desc _ _) (w839783 j) (w608196 j)
  have w464535 : IsEmpty ↥(S.w917469 S.v725453) := by
    have h2 : Set.range ⇑(S.w440371 S.v725453)
        = (((S.w673570 S.v725453).support : TopologicalSpace.Closeds ↥(S.v538031 S.v725453)) :
          Set ↥(S.v538031 S.v725453)) :=
      AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι _
    have h3 : (((S.w673570 S.v725453).support : TopologicalSpace.Closeds ↥(S.v538031 S.v725453)) :
        Set ↥(S.v538031 S.v725453)) = ∅ := by
      have h1 : S.w673570 S.v725453 = ⊤ := w203598
      simp [h1, AlgebraicGeometry.Scheme.IdealSheafData.support_top]
    rw [h3] at h2
    exact Set.range_eq_empty_iff.mp h2
  have htop : (S.w124268 h).v387898
      = eqToHom (w129261.w599029 (S.w344573 h)) ≫ (S.w344573 h).v387898 :=
    w129261.w285565 (S.w344573 h)
  have w841570 : (S.w344573 h).v387898 = (S.w344573 h).w011900 S.v725453 :=
    w129261.w440137 (S.w344573 h)
  have w408922 : AlgebraicGeometry.Smooth
      (((coprod.inr : S.w150375 S.v725453 ⟶ S.w755321 S.v725453) ≫
        (S.w344573 h).w011900 S.v725453) ≫ w864074) :=
    w536783 S
      (fun j => (coprod.inr : S.w150375 j ⟶ S.w755321 j) ≫ (S.w344573 h).w011900 j)
      w453590 w627014 S.v725453 le_rfl
  have w270179 : Dense ((((coprod.inr : S.w150375 S.v725453 ⟶ S.w755321 S.v725453) ≫
      (S.w344573 h).w011900 S.v725453)).base ⁻¹' (w864074.smoothLocus : Set ↥Y)) :=
    w972004 S
      (fun j => (coprod.inr : S.w150375 j ⟶ S.w755321 j) ≫ (S.w344573 h).w011900 j)
      w453590 w167755 S.v725453 le_rfl
  have w546425 : w628910 (w186931
      ((coprod.inr : S.w150375 S.v725453 ⟶ S.w755321 S.v725453) ≫
        (S.w344573 h).w011900 S.v725453) (w541461 w864074)) :=
    w798619 S
      (fun j => (coprod.inr : S.w150375 j ⟶ S.w755321 j) ≫ (S.w344573 h).w011900 j)
      w453590 w728486 w677780 w724807 w006250 w981115 w605623 w350897 S.v725453 le_rfl
  have w173505 : AlgebraicGeometry.Smooth ((S.w344573 h).w011900 S.v725453 ≫ w864074) := by
    refine w067649 (A := S.w917469 S.v725453) (P := S.w150375 S.v725453)
      ((S.w344573 h).w011900 S.v725453 ≫ w864074) w464535 ?_
    exact w680389 (Category.assoc _ _ _).symm w408922
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htop, w841570]
    refine w309970 _ _ _ ?_
    exact w173505
  · rw [htop, w841570]
    exact w905780 _ _
      (w700002 w240785 (S.w344573 h) S.v725453 le_rfl)
  · exact w615648 w864074 _ (w129261.w942974 _ w105267)
  · rw [htop, w841570]
    refine w651590 _ _ _ ?_
    exact w109602 (A := S.w917469 S.v725453) (P := S.w150375 S.v725453)
      _ _ w464535 w270179
  · exact w129261.w942974 _ w105267
  · rw [htop, w841570]
    refine w446433 _ _ _ ?_
    exact w526325 (A := S.w917469 S.v725453)
      (P := S.w150375 S.v725453) _ _ w464535 w546425

theorem w075589 (A : w940945.{u})
    (w246726 : w975425.{u}) (w937731 : w544082.{u})
    (w387345 : w650846.{u}) (w663913 : w650310 A w246726 w937731 w387345)
    (w203598 : w525470 A w246726 w937731 w387345)
    (w627014 : w468459 A w246726 w937731 w387345)
    (w167755 : w636871 A w246726 w937731 w387345)
    (w105267 : w111725 A w246726 w937731 w387345 w663913)
    (w728486 : w308387 A w246726 w937731 w387345)
    (w677780 : w049527 A w246726 w937731 w387345)
    (w724807 : w276015 A w246726 w937731 w387345)
    (w006250 : w871517 A w246726 w937731 w387345)
    (w605623 : w426672 A w246726 w937731 w387345)
    (w981115 : w804683 A w246726 w937731 w387345)
    (w350897 : w100512.{u}) (w240785 : w112257.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
      [AlgebraicGeometry.QuasiCompact w864074] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.IsAffine Y],
      w001512 k Y w864074
        ((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w124268 (w663913 k Y w864074)) := by
  intro k _ _ Y w864074 _ _ _ _
  exact w434248 (w322038.w657387 A w246726 w937731 w387345 k Y w864074)
    (w663913 k Y w864074) (w203598 k Y w864074) (w627014 k Y w864074) (w167755 k Y w864074) (w105267 k Y w864074)
    (w728486 k Y w864074) (w677780 k Y w864074) (w724807 k Y w864074) (w006250 k Y w864074) (w605623 k Y w864074)
    (w981115 k Y w864074) w350897 w240785

end w947660

end
