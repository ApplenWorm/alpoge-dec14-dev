import Mathlib
import R.M92452
import R.M25534
import R.M30114
import R.M66304
import R.M08729
import R.M97060
import R.M88821
import R.M17658
import R.M01475
import R.M19847
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace w947660

structure w322038 (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (w864074 : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType w864074] : Type (u + 1) where
  w516919 : w940945.{u}
  dim : ℕ
  emb : Y ⟶ w776099 k (ULift.{u} (Fin dim))
  w458994 : AlgebraicGeometry.IsClosedImmersion emb
  w631099 : w378854 (Scheme.Hom.ker emb)
  w095243 : emb ≫ w643991 k (ULift.{u} (Fin dim)) = w864074
  w051698 : AlgebraicGeometry.Smooth (w643991 k (ULift.{u} (Fin dim)))
  w556568 : w059955 (w643991 k (ULift.{u} (Fin dim)))
      ([] : List (w776099 k (ULift.{u} (Fin dim))).IdealSheafData)

namespace w322038

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]
  (S : w322038 k Y w864074)

abbrev w210473 : Scheme.{u} := w776099 k (ULift.{u} (Fin S.dim))

abbrev w398194 : S.w210473 ⟶ Spec (CommRingCat.of k) :=
  w643991 k (ULift.{u} (Fin S.dim))

def w047417 : w165114 S.w398194 (Scheme.Hom.ker S.emb)
    ([] : List S.w210473.IdealSheafData) :=
  haveI := S.w051698
  S.w516919 k S.w210473 S.w398194 (Scheme.Hom.ker S.emb) S.w631099 []
    S.w556568

def w481659 : w129261 S.w210473 := S.w047417.tow129261

abbrev v725453 : ℕ := S.w481659.length

abbrev v538031 (i : ℕ) : Scheme.{u} := S.w481659.v482225 i

abbrev w034668 (i : ℕ) : S.v538031 (i + 1) ⟶ S.v538031 i := S.w481659.w058096 i

abbrev w558126 (i : ℕ) : (S.v538031 i).IdealSheafData := S.w481659.center i

def w673570 (i : ℕ) : (S.v538031 i).IdealSheafData :=
  Nat.rec (motive := fun j => (S.v538031 j).IdealSheafData)
    (Scheme.Hom.ker (S.emb ≫ S.w481659.isoZero.inv))
    (fun j ih => w138317 (S.w034668 j) (S.w558126 j) ih) i

@[simp] theorem w714133 :
    S.w673570 0 = Scheme.Hom.ker (S.emb ≫ S.w481659.isoZero.inv) := rfl

@[simp] theorem w557306 (i : ℕ) :
    S.w673570 (i + 1) =
      w138317 (S.w034668 i) (S.w558126 i) (S.w673570 i) := rfl

abbrev w917469 (i : ℕ) : Scheme.{u} := (S.w673570 i).subscheme

abbrev w440371 (i : ℕ) : S.w917469 i ⟶ S.v538031 i := (S.w673570 i).subschemeι

theorem w053011 (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.v538031 i)] :
    TopologicalSpace.NoetherianSpace ↥(S.w917469 i) :=
  w105573 (S.w673570 i)

theorem w122061 (i : ℕ) :
    ∃ f : S.w917469 (i + 1) ⟶ S.w917469 i,
      f ≫ S.w440371 i = S.w440371 (i + 1) ≫ S.w034668 i := by
  have hle : S.w673570 i ≤ (S.w673570 (i + 1)).map (S.w034668 i) := by
    refine le_trans (Scheme.IdealSheafData.le_map_comap (S.w673570 i) (S.w034668 i)) ?_
    exact Scheme.IdealSheafData.map_mono (S.w034668 i)
      (w749210 (S.w034668 i) (S.w558126 i) (S.w673570 i))
  exact ⟨(S.w673570 (i + 1)).subschemeMap (S.w673570 i) (S.w034668 i) hle,
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ hle⟩

def w630109 (i : ℕ) : S.w917469 (i + 1) ⟶ S.w917469 i := (S.w122061 i).choose

theorem w744473 (i : ℕ) :
    S.w630109 i ≫ S.w440371 i = S.w440371 (i + 1) ≫ S.w034668 i :=
  (S.w122061 i).choose_spec

def w480388 (i : ℕ) : Set (Set ↥(S.w917469 i)) :=
  {C | C ∈ irreducibleComponents ↥(S.w917469 i) ∧
    (S.w440371 i).base '' C ⊆ ((S.w558126 i).support : Set ↥(S.v538031 i))}

theorem w920117 (i : ℕ) (C : Set ↥(S.w917469 i)) :
    C ∈ S.w480388 i ↔
      C ∈ irreducibleComponents ↥(S.w917469 i) ∧
        (S.w440371 i).base '' C ⊆ ((S.w558126 i).support : Set ↥(S.v538031 i)) := Iff.rfl

def w584232 (i : ℕ) : Set ↥(S.w917469 i) := ⋃₀ (S.w480388 i)

theorem w938959 (i : ℕ) : S.w584232 i = ⋃₀ (S.w480388 i) := rfl

theorem w637376 (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.w917469 i)] :
    IsClosed (S.w584232 i) := by
  have hfin : (irreducibleComponents ↥(S.w917469 i)).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hsub : S.w480388 i ⊆ irreducibleComponents ↥(S.w917469 i) := fun C hC =>
    ((S.w920117 i C).mp hC).1
  have w539228 : (S.w480388 i).Finite := Set.Finite.subset hfin hsub
  show IsClosed (⋃₀ (S.w480388 i))
  rw [Set.sUnion_eq_biUnion]
  exact Set.Finite.isClosed_biUnion w539228
    (fun C hC => isClosed_of_mem_irreducibleComponents C (hsub hC))

def w355446 (i : ℕ) : TopologicalSpace.Closeds ↥(S.w917469 i) :=
  ⟨closure (S.w584232 i), isClosed_closure⟩

theorem w175597 (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.w917469 i)] :
    (S.w355446 i : Set ↥(S.w917469 i)) = S.w584232 i := by
  show closure (S.w584232 i) = S.w584232 i
  exact (S.w637376 i).closure_eq

def w656670 (i : ℕ) : (S.w917469 i).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (S.w355446 i)

theorem w814144 (i : ℕ) :
    S.w656670 i = Scheme.IdealSheafData.vanishingIdeal (S.w355446 i) := rfl

abbrev w461403 (i : ℕ) : Scheme.{u} := (S.w656670 i).subscheme

abbrev w715223 (i : ℕ) : S.w461403 i ⟶ S.w917469 i := (S.w656670 i).subschemeι

def w893339 (i : ℕ) : (S.w917469 i).Opens := (S.w355446 i).compl

theorem w591710 (i : ℕ) :
    ((S.w893339 i : (S.w917469 i).Opens) : Set ↥(S.w917469 i)) =
      (S.w355446 i : Set ↥(S.w917469 i))ᶜ := rfl

def w277288 (i : ℕ) : (S.w917469 i).IdealSheafData :=
  (S.w558126 i).comap (S.w440371 i)

theorem w994380 (i : ℕ) :
    S.w277288 i = (S.w558126 i).comap (S.w440371 i) := rfl

def w531818 (i : ℕ) : (S.w917469 i).IdealSheafData :=
  Scheme.Hom.ker
    (((S.w277288 i).comap (S.w893339 i).ι).subschemeι ≫ (S.w893339 i).ι)

theorem w007188 (i : ℕ) :
    S.w531818 i =
      Scheme.Hom.ker
        (((S.w277288 i).comap (S.w893339 i).ι).subschemeι ≫
          (S.w893339 i).ι) := rfl

def w150375 (i : ℕ) : Scheme.{u} :=
  Nat.rec (motive := fun _ => Scheme.{u}) (⊥_ Scheme.{u})
    (fun j ih => ih ⨿ S.w461403 j) i

@[simp] theorem w936201 : S.w150375 0 = ⊥_ Scheme.{u} := rfl

@[simp] theorem w942475 (i : ℕ) :
    S.w150375 (i + 1) = (S.w150375 i ⨿ S.w461403 i) := rfl

abbrev w755321 (i : ℕ) : Scheme.{u} := S.w917469 i ⨿ S.w150375 i

def v735209 (i : ℕ) : S.w755321 (i + 1) ⟶ S.w755321 i :=
  coprod.desc (S.w630109 i ≫ coprod.inl)
    (coprod.desc (coprod.inr : S.w150375 i ⟶ S.w755321 i)
        (S.w715223 i ≫ coprod.inl) :
      S.w150375 i ⨿ S.w461403 i ⟶ S.w755321 i)

theorem w431206 (i : ℕ) :
    (coprod.inl : S.w917469 (i + 1) ⟶ S.w755321 (i + 1)) ≫ S.v735209 i =
      S.w630109 i ≫ (coprod.inl : S.w917469 i ⟶ S.w755321 i) := by
  exact coprod.inl_desc _ _

def w421159 (i : ℕ) : (S.w755321 i).IdealSheafData :=
  Scheme.Hom.ker
    ((S.w531818 i).subschemeι ≫ (coprod.inl : S.w917469 i ⟶ S.w755321 i))

theorem w580292 (i : ℕ) :
    S.w421159 i =
      Scheme.Hom.ker
        ((S.w531818 i).subschemeι ≫
          (coprod.inl : S.w917469 i ⟶ S.w755321 i)) := rfl

private theorem w622507 {Z W : Scheme.{u}} (I : Z.IdealSheafData)
    (g : W ⟶ Z) (e0 : W ≅ I.subscheme) (he0 : e0.hom ≫ I.subschemeι = g) :
    ∃ e : (I.subscheme ⨿ (⊥_ Scheme.{u})) ≅ W,
      (coprod.inl : I.subscheme ⟶ I.subscheme ⨿ (⊥_ Scheme.{u})) ≫ e.hom ≫ g =
        I.subschemeι := by
  refine ⟨(coprod.rightUnitor I.subscheme).trans e0.symm, ?_⟩
  have hunit : (coprod.inl : I.subscheme ⟶ I.subscheme ⨿ (⊥_ Scheme.{u})) ≫
      (coprod.rightUnitor I.subscheme).hom = 𝟙 I.subscheme := coprod.inl_desc _ _
  have h1 : (coprod.inl : I.subscheme ⟶ I.subscheme ⨿ (⊥_ Scheme.{u})) ≫
      ((coprod.rightUnitor I.subscheme).trans e0.symm).hom = e0.inv := by
    rw [Iso.trans_hom, ← Category.assoc, hunit, Category.id_comp, Iso.symm_hom]
  rw [← Category.assoc, h1, ← he0, ← Category.assoc, e0.inv_hom_id, Category.id_comp]

private theorem w260702 {W V : Scheme.{u}} (f : W ⟶ V)
    [AlgebraicGeometry.IsClosedImmersion f] :
    ∃ e : W ≅ (Scheme.Hom.ker f).subscheme,
      e.hom ≫ (Scheme.Hom.ker f).subschemeι = f := by
  have w079215 : AlgebraicGeometry.IsClosedImmersion (Scheme.Hom.ker f).subschemeι := inferInstance
  have hk : Scheme.Hom.ker (Scheme.Hom.ker f).subschemeι = Scheme.Hom.ker f :=
    Scheme.IdealSheafData.ker_subschemeι _
  have hα : AlgebraicGeometry.IsClosedImmersion.lift (Scheme.Hom.ker f).subschemeι f
      (le_of_eq hk) ≫ (Scheme.Hom.ker f).subschemeι = f :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  have hβ : AlgebraicGeometry.IsClosedImmersion.lift f (Scheme.Hom.ker f).subschemeι
      (le_of_eq hk.symm) ≫ f = (Scheme.Hom.ker f).subschemeι :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  have hm1 : CategoryTheory.Mono f := inferInstance
  have w304552 : CategoryTheory.Mono (Scheme.Hom.ker f).subschemeι := inferInstance
  refine ⟨⟨AlgebraicGeometry.IsClosedImmersion.lift (Scheme.Hom.ker f).subschemeι f (le_of_eq hk),
      AlgebraicGeometry.IsClosedImmersion.lift f (Scheme.Hom.ker f).subschemeι (le_of_eq hk.symm),
      ?_, ?_⟩, hα⟩
  · rw [← cancel_mono f, Category.assoc, hβ, hα, Category.id_comp]
  · rw [← cancel_mono (Scheme.Hom.ker f).subschemeι, Category.assoc, hα, hβ, Category.id_comp]

theorem w704920 :
    ∃ e : S.w755321 0 ≅ Y,
      (coprod.inl : S.w917469 0 ⟶ S.w755321 0) ≫ e.hom ≫
          (S.emb ≫ S.w481659.isoZero.inv) = S.w440371 0 := by
  have := S.w458994
  have hci : AlgebraicGeometry.IsClosedImmersion (S.emb ≫ S.w481659.isoZero.inv) :=
    inferInstance
  obtain ⟨e0, he0⟩ := w260702 (S.emb ≫ S.w481659.isoZero.inv)
  exact w622507 (Scheme.Hom.ker (S.emb ≫ S.w481659.isoZero.inv))
    (S.emb ≫ S.w481659.isoZero.inv) e0 he0

def w674280 : S.w755321 0 ≅ Y := S.w704920.choose

theorem w854631 :
    (coprod.inl : S.w917469 0 ⟶ S.w755321 0) ≫ S.w674280.hom ≫
        (S.emb ≫ S.w481659.isoZero.inv) = S.w440371 0 :=
  S.w704920.choose_spec

def w762801 : ℕᵒᵖ ⥤ Scheme.{u} :=
  (Functor.ofSequence (fun i => (S.v735209 i).op)).leftOp

theorem w781193 (i : ℕ) : S.w762801.obj (Opposite.op i) = S.w755321 i := rfl

theorem w439709 (i : ℕ) :
    S.w762801.map (homOfLE (Nat.le_succ i)).op = S.v735209 i := by
  show ((Functor.ofSequence fun j => (S.v735209 j).op).map (homOfLE (Nat.le_succ i))).unop
      = S.v735209 i
  rw [Functor.ofSequence_map_homOfLE_succ]
  rfl

def w336351 : Prop :=
  ∀ i, i < S.v725453 → w718279 (S.w762801.map (homOfLE (Nat.le_succ i)).op) (S.w421159 i)

def w344573 (h : S.w336351) : w129261 Y where
  length := S.v725453
  w719260 := S.w762801
  isoZero := S.w674280
  center := S.w421159
  w422292 := h

@[simp] theorem w689804 (h : S.w336351) : (S.w344573 h).length = S.v725453 := rfl

@[simp] theorem w086604 (h : S.w336351) : (S.w344573 h).w719260 = S.w762801 := rfl

theorem w363692 (h : S.w336351) : (S.w344573 h).isoZero = S.w674280 := rfl

@[simp] theorem w298130 (h : S.w336351) (i : ℕ) :
    (S.w344573 h).center i = S.w421159 i := rfl

def w124268 (h : S.w336351) : w129261 Y := (S.w344573 h).w284677

end w322038

def w322038.w657387 (A : w940945.{u}) (w246726 : w975425.{u})
    (w937731 : w544082.{u}) (w387345 : w650846.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074] :
    w322038 k Y w864074 where
  w516919 := A
  dim := (w246726 k Y w864074).choose
  emb := (w246726 k Y w864074).choose_spec.choose
  w458994 := (w246726 k Y w864074).choose_spec.choose_spec.1
  w631099 := (w246726 k Y w864074).choose_spec.choose_spec.2.1
  w095243 := (w246726 k Y w864074).choose_spec.choose_spec.2.2
  w051698 := w387345 k ((w246726 k Y w864074).choose)
  w556568 := w937731 k ((w246726 k Y w864074).choose)

def w650310 (A : w940945.{u}) (w246726 : w975425.{u})
    (w937731 : w544082.{u}) (w387345 : w650846.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (w322038.w657387 A w246726 w937731 w387345 k Y w864074).w336351

def w085903 (A : w940945.{u}) (w246726 : w975425.{u})
    (w937731 : w544082.{u}) (w387345 : w650846.{u})
    (h : w650310 A w246726 w937731 w387345) : w364034.{u} := by
  intro k _ _ Y w864074 _ _ _ _
  exact (w322038.w657387 A w246726 w937731 w387345 k Y w864074).w124268 (h k Y w864074)

end w947660

end
