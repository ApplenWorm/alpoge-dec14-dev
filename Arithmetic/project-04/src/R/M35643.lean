import Mathlib
import R.M92452
import R.M94334
import R.M25534
import R.M68617
import R.M73645
import R.M97060
import R.M29553
import R.M95754
import R.M21671
import R.M88869
import R.M10459
import R.M91027
import R.M30102
import R.M11996
import R.M69294
import R.M37858
import R.M17238
import R.M29989
import R.M96559
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace w947660

namespace w682550

private theorem w095656
    {P' X' Y' Z' : Scheme.{u}} {p₁ : P' ⟶ X'} {p₂ : P' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (hsq : IsPullback p₁ p₂ f' g') (hg : IsOpenImmersion g') : IsOpenImmersion p₁ :=
  MorphismProperty.of_isPullback hsq.flip hg

theorem w421815 {P X Y Z : Scheme.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hsq : IsPullback fst snd f g)
    (hg : w266125.w976215 g) :
    w266125.w976215 fst := by
  intro x
  obtain ⟨U, hxU, hU⟩ := hg (snd.base x)
  refine ⟨_, ?_, w095656
    ((isPullback_morphismRestrict snd U).flip.paste_horiz hsq) hU⟩
  exact hxU

abbrev w904524 (T : w933046.{u}) (w573381 : T.v225906)
    (i : (w461099.w616451 T w573381).idx) : Scheme.{u} :=
  (((w461099.w616451 T w573381).w187987 i : T.scheme.Opens) : Scheme.{u})

abbrev w355574 (T : w933046.{u}) (w573381 : T.v225906)
    (i : (w461099.w616451 T w573381).idx) :
    w904524 T w573381 i ⟶ (w461099.w679634 T w573381).scheme :=
  Sigma.ι (fun j : (w461099.w616451 T w573381).idx =>
    (((w461099.w616451 T w573381).w187987 j : T.scheme.Opens) : Scheme.{u})) i

theorem w603845 (T : w933046.{u}) (w573381 : T.v225906)
    (i : (w461099.w616451 T w573381).idx) :
    IsOpenImmersion (w355574 T w573381 i) := by
  have h : IsOpenImmersion (Sigma.ι (fun j : (w461099.w616451 T w573381).idx =>
      (((w461099.w616451 T w573381).w187987 j : T.scheme.Opens) : Scheme.{u})) i) :=
    inferInstance
  exact h

instance w070488 (T : w933046.{u}) (w573381 : T.v225906)
    (i : (w461099.w616451 T w573381).idx) :
    IsOpenImmersion (w355574 T w573381 i) :=
  w603845 T w573381 i

abbrev w092397 (T : w933046.{u}) (w573381 : T.v225906)
    (i : (w461099.w616451 T w573381).idx) :
    (w461099.w679634 T w573381).scheme.Opens :=
  (w355574 T w573381 i).opensRange

abbrev w558821 (T : w933046.{u}) (w573381 : T.v225906)
    (i : (w461099.w616451 T w573381).idx) : Scheme.{u} :=
  ((w092397 T w573381 i : (w461099.w679634 T w573381).scheme.Opens) : Scheme.{u})

theorem w969114 (T : w933046.{u}) (w573381 : T.v225906)
    (i : (w461099.w616451 T w573381).idx) :
    Set.range (w355574 T w573381 i).base = Set.range (w092397 T w573381 i).ι.base :=
  ((w092397 T w573381 i).range_ι).symm

def w071428 (T : w933046.{u}) (w573381 : T.v225906)
    (i : (w461099.w616451 T w573381).idx) :
    w904524 T w573381 i ≅ w558821 T w573381 i :=
  IsOpenImmersion.isoOfRangeEq (w355574 T w573381 i) (w092397 T w573381 i).ι (w969114 T w573381 i)

theorem w237298 (T : w933046.{u}) (w573381 : T.v225906)
    (i : (w461099.w616451 T w573381).idx) :
    (w071428 T w573381 i).hom ≫ (w092397 T w573381 i).ι = w355574 T w573381 i :=
  IsOpenImmersion.lift_fac (w092397 T w573381 i).ι (w355574 T w573381 i)
    (le_of_eq (w969114 T w573381 i))

theorem w035738 (T : w933046.{u}) (w573381 : T.v225906)
    (x : ↥(w461099.w679634 T w573381).scheme) :
    ∃ i : (w461099.w616451 T w573381).idx, x ∈ w092397 T w573381 i := by
  obtain ⟨⟨i, y⟩, hy⟩ := (AlgebraicGeometry.sigmaMk
    (fun j : (w461099.w616451 T w573381).idx =>
      (((w461099.w616451 T w573381).w187987 j : T.scheme.Opens) : Scheme.{u}))).surjective x
  refine ⟨i, ?_⟩
  show x ∈ Set.range (Sigma.ι (fun j : (w461099.w616451 T w573381).idx =>
    (((w461099.w616451 T w573381).w187987 j : T.scheme.Opens) : Scheme.{u})) i).base
  refine ⟨y, ?_⟩
  rw [← hy]
  simp

private theorem w476499 (T : w933046.{u}) (w573381 : T.v225906)
    (i : (w461099.w616451 T w573381).idx) :
    (w071428 T w573381 i).inv ≫ w355574 T w573381 i = (w092397 T w573381 i).ι := by
  apply AlgebraicGeometry.IsOpenImmersion.lift_fac

private theorem w522832 (T : w933046.{u}) (w573381 : T.v225906)
    (i : (w461099.w616451 T w573381).idx) :
    w355574 T w573381 i ≫ w461099.w830995 T w573381 =
      ((w461099.w616451 T w573381).w187987 i).ι := by
  rw [w461099.w668138]
  exact w244518 T.scheme (w461099.w616451 T w573381).w187987 i

theorem w858242 (T : w933046.{u}) (w573381 : T.v225906)
    (i : (w461099.w616451 T w573381).idx) :
    (w092397 T w573381 i).ι ≫ w461099.w830995 T w573381 =
      (w071428 T w573381 i).inv ≫ ((w461099.w616451 T w573381).w187987 i).ι := by
  have h := w476499 T w573381 i
  calc (w092397 T w573381 i).ι ≫ w461099.w830995 T w573381
      = ((w071428 T w573381 i).inv ≫ w355574 T w573381 i) ≫ w461099.w830995 T w573381 := by rw [h]
    _ = (w071428 T w573381 i).inv ≫ (w355574 T w573381 i ≫ w461099.w830995 T w573381) :=
        Category.assoc _ _ _
    _ = (w071428 T w573381 i).inv ≫ ((w461099.w616451 T w573381).w187987 i).ι := by
        rw [w522832 T w573381 i]

theorem w199820 (T : w933046.{u}) (w573381 : T.v225906)
    (i : (w461099.w616451 T w573381).idx)
    (J : (w461099.w679634 T w573381).scheme.IdealSheafData) :
    w360251 J (w092397 T w573381 i) = (J.comap (w355574 T w573381 i)).comap (w071428 T w573381 i).inv := by
  simp only [w830706, ← w476499 T w573381 i,
    Scheme.IdealSheafData.comap_comp]

theorem w184112 (T : w933046.{u}) (w573381 : T.v225906) :
    w266125.w976215 (w461099.w830995 T w573381) := by
  intro x
  obtain ⟨i, hxi⟩ := w035738 T w573381 x
  have hψ : IsOpenImmersion ((w092397 T w573381 i).ι ≫ w461099.w830995 T w573381) := by
    rw [w858242 T w573381 i]
    infer_instance
  refine ⟨w092397 T w573381 i, hxi, ?_⟩
  exact hψ

private theorem w904384 (T : w933046.{u}) (w573381 : T.v225906)
    (i : (w461099.w616451 T w573381).idx) {n : ℕ}
    (c : w624375 T.w011900 ((w461099.w616451 T w573381).w187987 i) n) :
    ((w071428 T w573381 i).inv ≫ c.map) ≫ w382548 T.base n =
      (w092397 T w573381 i).ι ≫ (w461099.w830995 T w573381 ≫ T.w011900) := by
  have h1 : c.map ≫ w382548 T.base n =
      ((w461099.w616451 T w573381).w187987 i).ι ≫ T.w011900 := c.w876678
  have h2 := w858242 T w573381 i
  calc ((w071428 T w573381 i).inv ≫ c.map) ≫ w382548 T.base n
      = (w071428 T w573381 i).inv ≫ (c.map ≫ w382548 T.base n) := Category.assoc _ _ _
    _ = (w071428 T w573381 i).inv ≫ (((w461099.w616451 T w573381).w187987 i).ι ≫ T.w011900) := by
        rw [h1]
    _ = ((w071428 T w573381 i).inv ≫ ((w461099.w616451 T w573381).w187987 i).ι) ≫ T.w011900 :=
        (Category.assoc _ _ _).symm
    _ = ((w092397 T w573381 i).ι ≫ w461099.w830995 T w573381) ≫ T.w011900 := by rw [h2]
    _ = (w092397 T w573381 i).ι ≫ (w461099.w830995 T w573381 ≫ T.w011900) :=
        Category.assoc _ _ _

private theorem w524555 (T : w933046.{u}) (w573381 : T.v225906)
    (i : (w461099.w616451 T w573381).idx) {n : ℕ}
    (c : w624375 T.w011900 ((w461099.w616451 T w573381).w187987 i) n) :
    AlgebraicGeometry.Etale ((w071428 T w573381 i).inv ≫ c.map) := by
  have : AlgebraicGeometry.Etale c.map := c.w790410
  have : IsIso (w071428 T w573381 i).inv := inferInstance
  have : IsOpenImmersion (w071428 T w573381 i).inv := inferInstance
  have : AlgebraicGeometry.Etale (w071428 T w573381 i).inv := inferInstance
  infer_instance

def w633686 (T : w933046.{u}) (w573381 : T.v225906)
    (i : (w461099.w616451 T w573381).idx) {n : ℕ}
    (c : w624375 T.w011900 ((w461099.w616451 T w573381).w187987 i) n) :
    w624375 (w461099.w830995 T w573381 ≫ T.w011900) (w092397 T w573381 i) n where
  map := (w071428 T w573381 i).inv ≫ c.map
  w876678 := w904384 T w573381 i c
  w790410 := w524555 T w573381 i c

theorem w377483 (T : w933046.{u}) (w573381 : T.v225906)
    (i : (w461099.w616451 T w573381).idx) {n : ℕ}
    (c : w624375 T.w011900 ((w461099.w616451 T w573381).w187987 i) n)
    (S : Finset (Fin n)) :
    (w633686 T w573381 i c).w230504 S = (c.w230504 S).comap (w071428 T w573381 i).inv := by
  have key : (w774289 T.base n S).comap ((w071428 T w573381 i).inv ≫ c.map)
      = ((w774289 T.base n S).comap c.map).comap (w071428 T w573381 i).inv := by
    rw [Scheme.IdealSheafData.comap_comp]
  have h1 : (w633686 T w573381 i c).w230504 S
      = (w774289 T.base n S).comap ((w071428 T w573381 i).inv ≫ c.map) :=
    w624375.w165618 (w633686 T w573381 i c) S
  have h2 : (c.w230504 S).comap (w071428 T w573381 i).inv
      = ((w774289 T.base n S).comap c.map).comap (w071428 T w573381 i).inv :=
    congrArg (fun J => J.comap (w071428 T w573381 i).inv) (w624375.w165618 c S)
  exact h1.trans (key.trans h2.symm)

private theorem w239034 {X : Scheme.{u}} {R : CommRingCat.{u}}
    (f : X ⟶ Spec R) (hf : AlgebraicGeometry.QuasiCompact f) : CompactSpace ↥X := by
  have := hf
  exact QuasiCompact.compactSpace_of_compactSpace f

private theorem w693612 (T : w933046.{u}) (w573381 : T.v225906)
    [AlgebraicGeometry.LocallyOfFiniteType T.w011900]
    (h : ∀ x : ↥T.scheme,
      w900427 (w461099.w029786 T w573381) x ≤ ((w461099.w821039 T : ℕ) : ℕ∞))
    (x : ↥T.scheme) :
    ∃ (V : T.scheme.Opens) (J : (V : Scheme.{u}).IdealSheafData),
      x ∈ V ∧ AlgebraicGeometry.IsAffineOpen V ∧
        ((Disjoint (w185976 (w461099.w029786 T w573381) (w461099.w821039 T))
              (V : Set ↥T.scheme) ∧ J = ⊤) ∨
          ∃ (n : ℕ) (c : w624375 T.w011900 V n) (j : Fin n),
            J = c.w230504 {j} ∧
              w302673.w692866 T.base T.w011900
                (w461099.w029786 T w573381) (w461099.w821039 T) c j) := by
  classical
  have := w573381.charZero
  have := w573381.smooth
  have hm : 1 ≤ w461099.w821039 T := w653332 T.mult
  by_cases hx : x ∈ w185976 (w461099.w029786 T w573381) (w461099.w821039 T)
  · have w472461 : w900427 (w461099.w029786 T w573381) x
        = ((w461099.w821039 T : ℕ) : ℕ∞) :=
      le_antisymm (h x) ((w995370 _ _ _).1 hx)
    obtain ⟨V, w440107, hxV, n, c, j, w171211, -⟩ :=
      w487909 T.base T.w011900 (w461099.w029786 T w573381) hm x w472461
    exact ⟨V, c.w230504 {j}, hxV, w440107, Or.inr ⟨n, c, j, rfl, w171211⟩⟩
  · have w005232 : IsClosed
        (w185976 (w461099.w029786 T w573381) (w461099.w821039 T)) :=
      w016028 T.base T.w011900 _ _
    obtain ⟨V, n, hxV, hVW, w440107, -⟩ :=
      w575558 T.w011900 x
        ⟨(w185976 (w461099.w029786 T w573381) (w461099.w821039 T))ᶜ,
          w005232.isOpen_compl⟩ hx
    refine ⟨V, ⊤, hxV, w440107, Or.inl ⟨?_, rfl⟩⟩
    refine Set.disjoint_left.2 ?_
    intro y hyS hyV
    exact (hVW hyV) hyS

theorem w456269 (T : w933046.{u}) (w573381 : T.v225906)
    (h : ∀ x : ↥T.scheme,
      w900427 (w461099.w029786 T w573381) x ≤ ((w461099.w821039 T : ℕ) : ℕ∞)) :
    ∃ D : w302673.w308291 T,
      w302673.w780449 T D w573381.w921582 (w461099.w029786 T w573381)
        (w461099.w821039 T) := by
  classical
  have := w573381.w921582
  have : CompactSpace ↥T.scheme := w239034 T.w011900 w573381.w004176
  choose V J hxV w440107 w359991 using w693612 T w573381 h
  have hcover : (Set.univ : Set ↥T.scheme) ⊆
      ⋃ x : ↥T.scheme, ((V x : T.scheme.Opens) : Set ↥T.scheme) := by
    intro y _
    exact Set.mem_iUnion.2 ⟨y, hxV y⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : ↥T.scheme => ((V x : T.scheme.Opens) : Set ↥T.scheme))
    (fun x => (V x).isOpen) hcover
  refine ⟨{ idx := {y : ↥T.scheme // y ∈ t},
            w789441 := inferInstance,
            w187987 := fun i => V i.1,
            w083489 := fun i => J i.1 }, ?_, ?_, ?_⟩
  · refine le_antisymm le_top ?_
    intro y _
    obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i, hi⟩, hyi⟩
  · exact fun i => w440107 i.1
  · exact fun i => w359991 i.1

def w485993 (T : w933046.{u}) (w573381 : T.v225906) : w933046.{u} where
  base := T.base
  scheme := T.scheme
  w011900 := T.w011900
  ideal := w461099.w029786 T w573381
  mult := w461099.w821039 T
  boundary := T.boundary

@[simp] theorem w213001 (T : w933046.{u}) (w573381 : T.v225906) :
    (w485993 T w573381).base = T.base := rfl

@[simp] theorem w747355 (T : w933046.{u}) (w573381 : T.v225906) :
    (w485993 T w573381).scheme = T.scheme := rfl

@[simp] theorem w889347 (T : w933046.{u}) (w573381 : T.v225906) :
    (w485993 T w573381).w011900 = T.w011900 := rfl

@[simp] theorem w608173 (T : w933046.{u}) (w573381 : T.v225906) :
    (w485993 T w573381).ideal = w461099.w029786 T w573381 := rfl

@[simp] theorem w203387 (T : w933046.{u}) (w573381 : T.v225906) :
    (w485993 T w573381).mult = w461099.w821039 T := rfl

@[simp] theorem w810757 (T : w933046.{u}) (w573381 : T.v225906) :
    (w485993 T w573381).boundary = T.boundary := rfl

theorem w332902 (T : w933046.{u}) (w573381 : T.v225906)
    (hnz : w378854 (w461099.w029786 T w573381)) :
    (w485993 T w573381).v225906 :=
  { charZero := w573381.charZero
    w921582 := w573381.w921582
    w388907 := hnz
    one_le_mult := w653332 T.mult
    w004176 := w573381.w004176
    smooth := w573381.smooth
    w240350 := w573381.w240350 }

theorem w676351 (T : w933046.{u}) (w573381 : T.v225906) :
    w461099.w679634 T w573381 =
      (w485993 T w573381).w140027 (w461099.w616451 T w573381).v333875
        (w461099.w830995 T w573381 ≫ T.w011900) (w461099.w830995 T w573381) :=
  rfl

theorem w332509 (T : w933046.{u}) (w573381 : T.v225906)
    (w926297 : w302673.w780449 T (w461099.w616451 T w573381) w573381.w921582
      (w461099.w029786 T w573381) (w461099.w821039 T)) :
    AlgebraicGeometry.IsAffine (w461099.w679634 T w573381).scheme :=
  w288151 T.scheme (w461099.w616451 T w573381).w187987 w926297.w949835

theorem w677545 (T : w933046.{u}) (w573381 : T.v225906)
    (w926297 : w302673.w780449 T (w461099.w616451 T w573381) w573381.w921582
      (w461099.w029786 T w573381) (w461099.w821039 T)) :
    AlgebraicGeometry.QuasiCompact (w461099.w830995 T w573381 ≫ T.w011900) := by
  have : AlgebraicGeometry.IsAffine ((w461099.w616451 T w573381).v333875) :=
    w332509 T w573381 w926297
  have : AlgebraicGeometry.IsAffine (w461099.w679634 T w573381).scheme :=
    w332509 T w573381 w926297
  have : Subsingleton ↥(AlgebraicGeometry.Spec (CommRingCat.of T.base)) := inferInstance
  constructor
  intro U w061485 w947655
  by_cases w494636 : U = ∅
  · subst w494636
    rw [Set.preimage_empty]
    exact isCompact_empty
  · have w079495 : U = Set.univ := by
      obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.mpr w494636
      refine Set.eq_univ_of_forall fun z => ?_
      rwa [Subsingleton.elim z u]
    subst w079495
    rw [Set.preimage_univ]
    exact isCompact_univ

theorem w469634 (ci : w938805.w223084.{u}) (T : w933046.{u})
    (w573381 : T.v225906)
    (w926297 : w302673.w780449 T (w461099.w616451 T w573381) w573381.w921582
      (w461099.w029786 T w573381) (w461099.w821039 T))
    (hnz : w378854 (w461099.w029786 T w573381)) :
    (w461099.w679634 T w573381).v225906 := by
  have w387345 : AlgebraicGeometry.Smooth (w461099.w830995 T w573381) :=
    w461099.w340016 T w573381
  have hqc : AlgebraicGeometry.QuasiCompact (w461099.w830995 T w573381 ≫ T.w011900) :=
    w677545 T w573381 w926297
  have key :=
    @w938805.w223084.w358637 ci (w485993 T w573381)
      (w332902 T w573381 hnz) (w461099.w616451 T w573381).v333875
      (w461099.w830995 T w573381 ≫ T.w011900) (w461099.w830995 T w573381) w387345 hqc rfl
  exact key

private theorem w567334 {C : Type u} [TopologicalSpace C] (h : IsEmpty C) :
    IsEmpty (TopologicalSpace.IrreducibleCloseds C) :=
  ⟨fun Z => h.elim Z.2.1.choose⟩

private theorem w326977 {C B : Type u} [TopologicalSpace C]
    [TopologicalSpace B] (h : IsEmpty C) :
    topologicalKrullDim C ≤ topologicalKrullDim B := by
  have := w567334 h
  show Order.krullDim (TopologicalSpace.IrreducibleCloseds C)
      ≤ Order.krullDim (TopologicalSpace.IrreducibleCloseds B)
  exact Order.krullDim_le_of_strictMono
    (fun Z : TopologicalSpace.IrreducibleCloseds C => isEmptyElim Z)
    (fun a _ _ => isEmptyElim a)

private theorem w712926 {B : Type u} [TopologicalSpace B] (b : B) :
    topologicalKrullDim B ≠ ⊥ := by
  intro hb
  have hb' : Order.krullDim (TopologicalSpace.IrreducibleCloseds B) = ⊥ := hb
  have hE : IsEmpty (TopologicalSpace.IrreducibleCloseds B) := Order.krullDim_eq_bot_iff.mp hb'
  exact hE.elim ⟨closure {b}, isIrreducible_singleton.closure, isClosed_closure⟩

private theorem w446215 {P Q : Scheme.{u}} (f : P ⟶ Q)
    (h : IsOpenImmersion f) : topologicalKrullDim ↥P ≤ topologicalKrullDim ↥Q := by
  have := h
  exact f.isOpenEmbedding.isInducing.topologicalKrullDim_le

private theorem w489089 (T : w933046.{u}) (w573381 : T.v225906)
    (i : (w461099.w616451 T w573381).idx) :
    topologicalKrullDim
        ↥(↑(w092397 T w573381 i) : Set ↥(w461099.w679634 T w573381).scheme)
      ≤ topologicalKrullDim ↥T.scheme := by
  have hψ : IsOpenImmersion ((w092397 T w573381 i).ι ≫ w461099.w830995 T w573381) := by
    rw [w858242 T w573381 i]
    infer_instance
  exact w446215
    ((w092397 T w573381 i).ι ≫ w461099.w830995 T w573381) hψ

theorem w604523 (T : w933046.{u}) (w573381 : T.v225906) :
    w217395 (w461099.w679634 T w573381).scheme ≤ T.dim := by
  have hd : topologicalKrullDim ↥T.scheme < ⊤ := w573381.w658591
  by_cases w706548 : IsEmpty ↥T.scheme
  · have hce : IsEmpty ↥(w461099.w679634 T w573381).scheme :=
      ⟨fun x => w706548.elim ((w461099.w830995 T w573381).base x)⟩
    exact w031726 _ _
      (w326977 hce) hd
  · obtain ⟨y⟩ : Nonempty ↥T.scheme := not_isEmpty_iff.mp w706548
    have hbot : topologicalKrullDim ↥T.scheme ≠ ⊥ := w712926 y
    obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp hbot
    have w900614 : m ≠ ⊤ := by
      rintro rfl
      rw [WithBot.coe_top] at hm
      rw [← hm] at hd
      exact lt_irrefl _ hd
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp w900614
    have w714195 : topologicalKrullDim ↥T.scheme = ((k : ℕ) : WithBot ℕ∞) := by
      rw [← hm, ← hk]
      norm_cast
    refine w031726 _ _ ?_ hd
    rw [w714195]
    refine w646434
      (fun i : (w461099.w616451 T w573381).idx =>
        (↑(w092397 T w573381 i) : Set ↥(w461099.w679634 T w573381).scheme))
      (fun i => (w092397 T w573381 i).isOpen) ?_ k ?_
    · refine Set.eq_univ_of_forall fun x => ?_
      obtain ⟨i, hi⟩ := w035738 T w573381 x
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    · intro i
      have w347990 := w489089 T w573381 i
      rw [w714195] at w347990
      exact w347990

end w682550

end w947660

end
