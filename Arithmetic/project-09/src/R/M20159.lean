import Mathlib
import R.M92452
import R.M30114
import R.M66304
import R.M08729
import R.M88821
import R.M21731
import R.M01475
import R.M31313
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace w947660

structure w534533 (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (w864074 : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType w864074] : Type (u + 1) where
  w210473 : Scheme.{u}
  w398194 : w210473 ⟶ Spec (CommRingCat.of k)
  w517248 : AlgebraicGeometry.IsAffine w210473
  w351380 : AlgebraicGeometry.Smooth w398194
  w480141 : AlgebraicGeometry.LocallyOfFiniteType w398194
  w874195 : AlgebraicGeometry.QuasiCompact w398194
  emb : Y ⟶ w210473
  w137800 : AlgebraicGeometry.IsClosedImmersion emb
  w095243 : emb ≫ w398194 = w864074
  w481659 : w129261 w210473

namespace w534533

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]

instance w806859 (T : w534533 k Y w864074) :
    AlgebraicGeometry.IsAffine T.w210473 := T.w517248

instance w317228 (T : w534533 k Y w864074) :
    AlgebraicGeometry.Smooth T.w398194 := T.w351380

instance w895013 (T : w534533 k Y w864074) :
    AlgebraicGeometry.LocallyOfFiniteType T.w398194 :=
  T.w480141

instance w631664 (T : w534533 k Y w864074) :
    AlgebraicGeometry.QuasiCompact T.w398194 := T.w874195

instance w116230 (T : w534533 k Y w864074) :
    AlgebraicGeometry.IsClosedImmersion T.emb := T.w137800

variable (T : w534533 k Y w864074)

abbrev v725453 : ℕ := T.w481659.length

abbrev v538031 (i : ℕ) : Scheme.{u} := T.w481659.v482225 i

abbrev w034668 (i : ℕ) : T.v538031 (i + 1) ⟶ T.v538031 i := T.w481659.w058096 i

abbrev w558126 (i : ℕ) : (T.v538031 i).IdealSheafData := T.w481659.center i

def w673570 (i : ℕ) : (T.v538031 i).IdealSheafData :=
  Nat.rec (motive := fun j => (T.v538031 j).IdealSheafData)
    (Scheme.Hom.ker (T.emb ≫ T.w481659.isoZero.inv))
    (fun j ih => w138317 (T.w034668 j) (T.w558126 j) ih) i

@[simp] theorem w714133 :
    T.w673570 0 = Scheme.Hom.ker (T.emb ≫ T.w481659.isoZero.inv) := rfl

@[simp] theorem w557306 (i : ℕ) :
    T.w673570 (i + 1) =
      w138317 (T.w034668 i) (T.w558126 i) (T.w673570 i) := rfl

abbrev w917469 (i : ℕ) : Scheme.{u} := (T.w673570 i).subscheme

abbrev w440371 (i : ℕ) : T.w917469 i ⟶ T.v538031 i := (T.w673570 i).subschemeι

theorem w293241 (i : ℕ) :
    (T.w673570 i).comap (T.w034668 i) ≤ T.w673570 (i + 1) :=
  w749210 _ _ _

theorem w122061 (i : ℕ) :
    ∃ f : T.w917469 (i + 1) ⟶ T.w917469 i,
      f ≫ T.w440371 i = T.w440371 (i + 1) ≫ T.w034668 i := by
  have hle : T.w673570 i ≤ (T.w673570 (i + 1)).map (T.w034668 i) :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mpr (T.w293241 i)
  exact ⟨(T.w673570 (i + 1)).subschemeMap (T.w673570 i) (T.w034668 i) hle,
    Scheme.IdealSheafData.subschemeMap_subschemeι (T.w673570 (i + 1)) (T.w673570 i)
      (T.w034668 i) hle⟩

def w630109 (i : ℕ) : T.w917469 (i + 1) ⟶ T.w917469 i := (T.w122061 i).choose

theorem w744473 (i : ℕ) :
    T.w630109 i ≫ T.w440371 i = T.w440371 (i + 1) ≫ T.w034668 i :=
  (T.w122061 i).choose_spec

def w480388 (i : ℕ) : Set (Set ↥(T.w917469 i)) :=
  {C | C ∈ irreducibleComponents ↥(T.w917469 i) ∧
    (T.w440371 i).base '' C ⊆ ((T.w558126 i).support : Set ↥(T.v538031 i))}

theorem w920117 (i : ℕ) (C : Set ↥(T.w917469 i)) :
    C ∈ T.w480388 i ↔
      C ∈ irreducibleComponents ↥(T.w917469 i) ∧
        (T.w440371 i).base '' C ⊆ ((T.w558126 i).support : Set ↥(T.v538031 i)) := Iff.rfl

def w584232 (i : ℕ) : Set ↥(T.w917469 i) := ⋃₀ (T.w480388 i)

theorem w938959 (i : ℕ) : T.w584232 i = ⋃₀ (T.w480388 i) := rfl

theorem w637376 (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(T.w917469 i)] :
    IsClosed (T.w584232 i) := by
  have w140992 : (irreducibleComponents ↥(T.w917469 i)).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hsub : T.w480388 i ⊆ irreducibleComponents ↥(T.w917469 i) :=
    fun C hC => ((T.w920117 i C).mp hC).1
  have hfin : (T.w480388 i).Finite := w140992.subset hsub
  rw [T.w938959 i, Set.sUnion_eq_biUnion]
  exact hfin.isClosed_biUnion fun C hC => isClosed_of_mem_irreducibleComponents _ (hsub hC)

def w355446 (i : ℕ) : TopologicalSpace.Closeds ↥(T.w917469 i) :=
  ⟨closure (T.w584232 i), isClosed_closure⟩

theorem w175597 (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(T.w917469 i)] :
    (T.w355446 i : Set ↥(T.w917469 i)) = T.w584232 i := by
  show closure (T.w584232 i) = T.w584232 i
  exact (T.w637376 i).closure_eq

def w656670 (i : ℕ) : (T.w917469 i).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (T.w355446 i)

theorem w814144 (i : ℕ) :
    T.w656670 i = Scheme.IdealSheafData.vanishingIdeal (T.w355446 i) := rfl

abbrev w461403 (i : ℕ) : Scheme.{u} := (T.w656670 i).subscheme

abbrev w715223 (i : ℕ) : T.w461403 i ⟶ T.w917469 i := (T.w656670 i).subschemeι

def w893339 (i : ℕ) : (T.w917469 i).Opens := (T.w355446 i).compl

theorem w591710 (i : ℕ) :
    ((T.w893339 i : (T.w917469 i).Opens) : Set ↥(T.w917469 i)) =
      (T.w355446 i : Set ↥(T.w917469 i))ᶜ := rfl

def w277288 (i : ℕ) : (T.w917469 i).IdealSheafData :=
  (T.w558126 i).comap (T.w440371 i)

theorem w994380 (i : ℕ) :
    T.w277288 i = (T.w558126 i).comap (T.w440371 i) := rfl

def w531818 (i : ℕ) : (T.w917469 i).IdealSheafData :=
  Scheme.Hom.ker
    (((T.w277288 i).comap (T.w893339 i).ι).subschemeι ≫ (T.w893339 i).ι)

theorem w007188 (i : ℕ) :
    T.w531818 i =
      Scheme.Hom.ker
        (((T.w277288 i).comap (T.w893339 i).ι).subschemeι ≫
          (T.w893339 i).ι) := rfl

def w150375 (i : ℕ) : Scheme.{u} :=
  Nat.rec (motive := fun _ => Scheme.{u}) (⊥_ Scheme.{u})
    (fun j ih => ih ⨿ T.w461403 j) i

@[simp] theorem w936201 : T.w150375 0 = ⊥_ Scheme.{u} := rfl

@[simp] theorem w942475 (i : ℕ) :
    T.w150375 (i + 1) = (T.w150375 i ⨿ T.w461403 i) := rfl

abbrev w755321 (i : ℕ) : Scheme.{u} := T.w917469 i ⨿ T.w150375 i

def v735209 (i : ℕ) : T.w755321 (i + 1) ⟶ T.w755321 i :=
  coprod.desc (T.w630109 i ≫ coprod.inl)
    (coprod.desc (coprod.inr : T.w150375 i ⟶ T.w755321 i)
        (T.w715223 i ≫ coprod.inl) :
      T.w150375 i ⨿ T.w461403 i ⟶ T.w755321 i)

theorem w431206 (i : ℕ) :
    (coprod.inl : T.w917469 (i + 1) ⟶ T.w755321 (i + 1)) ≫ T.v735209 i =
      T.w630109 i ≫ (coprod.inl : T.w917469 i ⟶ T.w755321 i) := by
  exact coprod.inl_desc (T.w630109 i ≫ (coprod.inl : T.w917469 i ⟶ T.w755321 i))
    (coprod.desc (coprod.inr : T.w150375 i ⟶ T.w755321 i)
      (T.w715223 i ≫ (coprod.inl : T.w917469 i ⟶ T.w755321 i)) :
      T.w150375 i ⨿ T.w461403 i ⟶ T.w755321 i)

theorem w280722 (i : ℕ) :
    (coprod.inl : T.w150375 i ⟶ T.w150375 (i + 1)) ≫
        (coprod.inr : T.w150375 (i + 1) ⟶ T.w755321 (i + 1)) ≫ T.v735209 i =
      (coprod.inr : T.w150375 i ⟶ T.w755321 i) := by
  have h : (coprod.inr : T.w150375 (i + 1) ⟶ T.w755321 (i + 1)) ≫ T.v735209 i =
      (coprod.desc (coprod.inr : T.w150375 i ⟶ T.w755321 i)
          (T.w715223 i ≫ (coprod.inl : T.w917469 i ⟶ T.w755321 i)) :
        T.w150375 i ⨿ T.w461403 i ⟶ T.w755321 i) :=
    coprod.inr_desc _ _
  exact Eq.trans
    (congrArg
      (fun f : T.w150375 (i + 1) ⟶ T.w755321 i =>
        (coprod.inl : T.w150375 i ⟶ T.w150375 (i + 1)) ≫ f) h)
    (coprod.inl_desc (coprod.inr : T.w150375 i ⟶ T.w755321 i)
      (T.w715223 i ≫ (coprod.inl : T.w917469 i ⟶ T.w755321 i)))

theorem w344167 (i : ℕ) :
    (coprod.inr : T.w461403 i ⟶ T.w150375 (i + 1)) ≫
        (coprod.inr : T.w150375 (i + 1) ⟶ T.w755321 (i + 1)) ≫ T.v735209 i =
      T.w715223 i ≫ (coprod.inl : T.w917469 i ⟶ T.w755321 i) := by
  have h1 : (coprod.inr : T.w150375 (i + 1) ⟶ T.w755321 (i + 1)) ≫ T.v735209 i =
      (coprod.desc (coprod.inr : T.w150375 i ⟶ T.w755321 i)
          (T.w715223 i ≫ (coprod.inl : T.w917469 i ⟶ T.w755321 i)) :
        T.w150375 i ⨿ T.w461403 i ⟶ T.w755321 i) :=
    coprod.inr_desc _ _
  have h2 : (coprod.inr : T.w461403 i ⟶ T.w150375 i ⨿ T.w461403 i) ≫
      (coprod.desc (coprod.inr : T.w150375 i ⟶ T.w755321 i)
          (T.w715223 i ≫ (coprod.inl : T.w917469 i ⟶ T.w755321 i)) :
        T.w150375 i ⨿ T.w461403 i ⟶ T.w755321 i) =
      T.w715223 i ≫ (coprod.inl : T.w917469 i ⟶ T.w755321 i) :=
    coprod.inr_desc _ _
  exact Eq.trans
    (congrArg
      (fun f : T.w150375 (i + 1) ⟶ T.w755321 i =>
        (coprod.inr : T.w461403 i ⟶ T.w150375 (i + 1)) ≫ f) h1)
    h2

def w421159 (i : ℕ) : (T.w755321 i).IdealSheafData :=
  Scheme.Hom.ker
    ((T.w531818 i).subschemeι ≫ (coprod.inl : T.w917469 i ⟶ T.w755321 i))

theorem w580292 (i : ℕ) :
    T.w421159 i =
      Scheme.Hom.ker
        ((T.w531818 i).subschemeι ≫
          (coprod.inl : T.w917469 i ⟶ T.w755321 i)) := rfl

private theorem w959021 {X Z : Scheme.{u}} (g : Z ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion g] :
    ∃ u : (Scheme.Hom.ker g).subscheme ≅ Z, u.hom ≫ g = (Scheme.Hom.ker g).subschemeι :=
  ⟨(asIso g.toImage).symm, by
    rw [Iso.symm_hom, asIso_inv, IsIso.inv_comp_eq, Scheme.Hom.toImage_imageι]⟩

private theorem w674417 {A B Z : Scheme.{u}}
    (hB : IsInitial B) (u : A ≅ Z) :
    ∃ e : (A ⨿ B) ≅ Z, (coprod.inl : A ⟶ A ⨿ B) ≫ e.hom = u.hom := by
  refine ⟨⟨coprod.desc u.hom (hB.to Z), u.inv ≫ coprod.inl, ?_, ?_⟩, coprod.inl_desc _ _⟩
  · refine coprod.hom_ext ?_ ?_
    · calc (coprod.inl : A ⟶ A ⨿ B) ≫ (coprod.desc u.hom (hB.to Z) ≫ (u.inv ≫ coprod.inl))
          = ((coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc u.hom (hB.to Z)) ≫
              (u.inv ≫ (coprod.inl : A ⟶ A ⨿ B)) := (Category.assoc _ _ _).symm
        _ = u.hom ≫ (u.inv ≫ (coprod.inl : A ⟶ A ⨿ B)) :=
            congrArg (fun t => t ≫ (u.inv ≫ (coprod.inl : A ⟶ A ⨿ B))) (coprod.inl_desc _ _)
        _ = (u.hom ≫ u.inv) ≫ (coprod.inl : A ⟶ A ⨿ B) := (Category.assoc _ _ _).symm
        _ = 𝟙 A ≫ (coprod.inl : A ⟶ A ⨿ B) :=
            congrArg (fun t => t ≫ (coprod.inl : A ⟶ A ⨿ B)) u.hom_inv_id
        _ = (coprod.inl : A ⟶ A ⨿ B) := Category.id_comp _
        _ = (coprod.inl : A ⟶ A ⨿ B) ≫ 𝟙 (A ⨿ B) := (Category.comp_id _).symm
    · exact hB.hom_ext _ _
  · calc (u.inv ≫ (coprod.inl : A ⟶ A ⨿ B)) ≫ coprod.desc u.hom (hB.to Z)
        = u.inv ≫ ((coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc u.hom (hB.to Z)) :=
          Category.assoc _ _ _
      _ = u.inv ≫ u.hom := congrArg (fun t => u.inv ≫ t) (coprod.inl_desc _ _)
      _ = 𝟙 Z := u.inv_hom_id

theorem w704920 :
    ∃ e : T.w755321 0 ≅ Y,
      (coprod.inl : T.w917469 0 ⟶ T.w755321 0) ≫ e.hom ≫
          (T.emb ≫ T.w481659.isoZero.inv) = T.w440371 0 := by
  have : AlgebraicGeometry.IsClosedImmersion (T.emb ≫ T.w481659.isoZero.inv) := inferInstance
  obtain ⟨u, hu⟩ := w959021
    (T.emb ≫ T.w481659.isoZero.inv)
  have hB : IsInitial (T.w150375 0) := initialIsInitial
  obtain ⟨e, he⟩ :=
    w674417 (A := T.w917469 0) (B := T.w150375 0) (Z := Y) hB u
  refine ⟨e, ?_⟩
  refine Eq.trans ?_ hu
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  exact congrArg (fun t => t ≫ (T.emb ≫ T.w481659.isoZero.inv)) he

def w674280 : T.w755321 0 ≅ Y := T.w704920.choose

theorem w854631 :
    (coprod.inl : T.w917469 0 ⟶ T.w755321 0) ≫ T.w674280.hom ≫
        (T.emb ≫ T.w481659.isoZero.inv) = T.w440371 0 :=
  T.w704920.choose_spec

def w762801 : ℕᵒᵖ ⥤ Scheme.{u} :=
  (Functor.ofSequence (fun i => (T.v735209 i).op)).leftOp

theorem w781193 (i : ℕ) : T.w762801.obj (Opposite.op i) = T.w755321 i := rfl

theorem w439709 (i : ℕ) :
    T.w762801.map (homOfLE (Nat.le_succ i)).op = T.v735209 i := by
  show ((Functor.ofSequence (fun j => (T.v735209 j).op)).map
      (homOfLE (Nat.le_succ i))).unop = T.v735209 i
  rw [Functor.ofSequence_map_homOfLE_succ]
  rfl

def w336351 : Prop :=
  ∀ i, i < T.v725453 → w718279 (T.w762801.map (homOfLE (Nat.le_succ i)).op) (T.w421159 i)

def w344573 (h : T.w336351) : w129261 Y where
  length := T.v725453
  w719260 := T.w762801
  isoZero := T.w674280
  center := T.w421159
  w422292 := h

@[simp] theorem w689804 (h : T.w336351) : (T.w344573 h).length = T.v725453 := rfl

@[simp] theorem w086604 (h : T.w336351) : (T.w344573 h).w719260 = T.w762801 := rfl

theorem w363692 (h : T.w336351) : (T.w344573 h).isoZero = T.w674280 := rfl

@[simp] theorem w298130 (h : T.w336351) (i : ℕ) :
    (T.w344573 h).center i = T.w421159 i := rfl

def w124268 (h : T.w336351) : w129261 Y := (T.w344573 h).w284677

end w534533

private theorem w150529 (k : Type u) [Field k] (n : ℕ) :
    AlgebraicGeometry.LocallyOfFiniteType (w643991 k (ULift.{u} (Fin n))) := by
  unfold w643991
  infer_instance

private theorem w294558 (k : Type u) [Field k] (n : ℕ) :
    AlgebraicGeometry.QuasiCompact (w643991 k (ULift.{u} (Fin n))) := by
  unfold w643991
  infer_instance

namespace w322038

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]

def w386473 (S : w322038 k Y w864074) : w534533 k Y w864074 where
  w210473 := S.w210473
  w398194 := S.w398194
  w517248 := inferInstance
  w351380 := S.w051698
  w480141 := w150529 k S.dim
  w874195 := w294558 k S.dim
  emb := S.emb
  w137800 := S.w458994
  w095243 := S.w095243
  w481659 := S.w481659

theorem w105784 (S : w322038 k Y w864074) :
    S.w386473.w210473 = S.w210473 := rfl

theorem w850716 (S : w322038 k Y w864074) :
    S.w386473.emb = S.emb := rfl

theorem w986024 (S : w322038 k Y w864074) :
    S.w386473.w481659 = S.w481659 := rfl

theorem w458812 (S : w322038 k Y w864074) (i : ℕ) :
    S.w386473.v538031 i = S.v538031 i := rfl

theorem w790835 (S : w322038 k Y w864074) (i : ℕ) :
    S.w386473.w673570 i = S.w673570 i := rfl

theorem w460939 (S : w322038 k Y w864074) :
    S.w386473.w336351 ↔ S.w336351 := Iff.rfl

theorem w994161 (S : w322038 k Y w864074) (h : S.w336351) :
    S.w386473.w344573 ((w460939 S).mpr h) = S.w344573 h := rfl

theorem w831007 (S : w322038 k Y w864074) (h : S.w336351) :
    S.w386473.w124268 ((w460939 S).mpr h) = S.w124268 h := by
  show (S.w386473.w344573 ((w460939 S).mpr h)).w284677
      = (S.w344573 h).w284677
  exact congrArg w129261.w284677 (w994161 S h)

end w322038

namespace w716446

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]

def w386473 (D : w716446 k Y w864074) (A : w940945.{u}) : w534533 k Y w864074 where
  w210473 := D.w210473
  w398194 := D.w398194
  w517248 := D.w517248
  w351380 := D.w351380
  w480141 := D.w480141
  w874195 := D.w874195
  emb := D.emb
  w137800 := D.w137800
  w095243 := D.comp_eq
  w481659 :=
    (A k D.w210473 D.w398194 (Scheme.Hom.ker D.emb) D.w607529
      ([] : List D.w210473.IdealSheafData) D.w113245).tow129261

theorem w105784 (D : w716446 k Y w864074) (A : w940945.{u}) :
    (D.w386473 A).w210473 = D.w210473 := rfl

theorem w850716 (D : w716446 k Y w864074) (A : w940945.{u}) :
    (D.w386473 A).emb = D.emb := rfl

theorem w986024 (D : w716446 k Y w864074) (A : w940945.{u}) :
    (D.w386473 A).w481659 =
      (A k D.w210473 D.w398194 (Scheme.Hom.ker D.emb) D.w607529
        ([] : List D.w210473.IdealSheafData) D.w113245).tow129261 := rfl

end w716446

def w676762 (A : w940945.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : w716446 k Y w864074),
    (D.w386473 A).w336351

def w315263 (A : w940945.{u}) (h : w676762 A) : w874185.{u} := by
  intro k _ _ Y w864074 _ _ _ _ D
  exact (D.w386473 A).w124268 (h k Y w864074 D)

theorem w780760 (A : w940945.{u}) (h : w676762 A)
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : w716446 k Y w864074) :
    w315263 A h k Y w864074 D = (D.w386473 A).w124268 (h k Y w864074 D) := rfl

def w697795 (w246726 : w975425.{u})
    (w937731 : w544082.{u}) (w387345 : w650846.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074] :
    w716446 k Y w864074 where
  w210473 := w776099 k (ULift.{u} (Fin (w246726 k Y w864074).choose))
  w398194 := w643991 k (ULift.{u} (Fin (w246726 k Y w864074).choose))
  emb := (w246726 k Y w864074).choose_spec.choose
  w517248 := inferInstance
  w351380 := w387345 k ((w246726 k Y w864074).choose)
  w480141 :=
    w150529 k ((w246726 k Y w864074).choose)
  w874195 :=
    w294558 k ((w246726 k Y w864074).choose)
  w137800 := (w246726 k Y w864074).choose_spec.choose_spec.1
  w607529 := (w246726 k Y w864074).choose_spec.choose_spec.2.1
  comp_eq := (w246726 k Y w864074).choose_spec.choose_spec.2.2
  w113245 := w937731 k ((w246726 k Y w864074).choose)

theorem w773537 (A : w940945.{u}) (w246726 : w975425.{u})
    (w937731 : w544082.{u}) (w387345 : w650846.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074] :
    (w697795 w246726 w937731 w387345 k Y w864074).w386473 A =
      (w322038.w657387 A w246726 w937731 w387345 k Y w864074).w386473 := rfl

def w238539 (w246726 : w975425.{u})
    (w937731 : w544082.{u}) (w387345 : w650846.{u}) :
    w993687.{u} := by
  intro k _ _ Y w864074 _ _ _ _
  exact w697795 w246726 w937731 w387345 k Y w864074

theorem w432939 (w246726 : w975425.{u})
    (w937731 : w544082.{u}) (w387345 : w650846.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] :
    w238539 w246726 w937731 w387345 k Y w864074 = w697795 w246726 w937731 w387345 k Y w864074 := rfl

theorem w779746 (A : w940945.{u}) (h : w676762 A)
    (w246726 : w975425.{u}) (w937731 : w544082.{u})
    (w387345 : w650846.{u}) (hw : w650310 A w246726 w937731 w387345)
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] :
    w315263 A h k Y w864074 (w697795 w246726 w937731 w387345 k Y w864074) =
      w085903 A w246726 w937731 w387345 hw k Y w864074 := by
  have hT := w773537 A w246726 w937731 w387345 k Y w864074
  have key : ∀ (T₁ T₂ : w534533 k Y w864074), T₁ = T₂ →
      ∀ (h₁ : T₁.w336351) (h₂ : T₂.w336351),
        T₁.w124268 h₁ = T₂.w124268 h₂ := by
    rintro T₁ T₂ rfl h₁ h₂
    rfl
  calc w315263 A h k Y w864074 (w697795 w246726 w937731 w387345 k Y w864074)
      = ((w697795 w246726 w937731 w387345 k Y w864074).w386473 A).w124268
          (h k Y w864074 (w697795 w246726 w937731 w387345 k Y w864074)) :=
        w780760 A h k Y w864074 (w697795 w246726 w937731 w387345 k Y w864074)
    _ = ((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w386473).w124268
          ((w322038.w460939
            (w322038.w657387 A w246726 w937731 w387345 k Y w864074)).mpr (hw k Y w864074)) :=
        key _ _ hT _ _
    _ = (w322038.w657387 A w246726 w937731 w387345 k Y w864074).w124268 (hw k Y w864074) :=
        w322038.w831007 (w322038.w657387 A w246726 w937731 w387345 k Y w864074)
          (hw k Y w864074)
    _ = w085903 A w246726 w937731 w387345 hw k Y w864074 := rfl

end w947660

end
