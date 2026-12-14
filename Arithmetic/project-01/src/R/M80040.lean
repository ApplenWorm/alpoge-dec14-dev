import Mathlib
import R.M25534
import R.M61719
import R.M68617
import R.M73645
import R.M97060
import R.M29553
import R.M55916
import R.M29073
import R.M21671
import R.M99909
import R.M80962
import R.M10459
import R.M91027
import R.M69294
import R.M17238
import R.M96559
import R.M35643
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace w947660

private theorem w268834 {k : Type u} [Field k] {X Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of k)} (g : X ⟶ Y) {U : Y.Opens} {n : ℕ}
    (c : w624375 q U n) :
    (morphismRestrict g U ≫ c.map) ≫ w382548 k n =
      AlgebraicGeometry.Scheme.Opens.ι ((TopologicalSpace.Opens.map g.base).obj U) ≫ (g ≫ q) := by
  rw [Category.assoc, c.w876678, ← Category.assoc, morphismRestrict_ι, Category.assoc]

private theorem w984737 {k : Type u} [Field k] {X Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of k)} (g : X ⟶ Y) [AlgebraicGeometry.Etale g]
    {U : Y.Opens} {n : ℕ} (c : w624375 q U n) :
    AlgebraicGeometry.Etale (morphismRestrict g U ≫ c.map) := by
  have := c.w790410
  infer_instance

def w624375.w784267 {k : Type u} [Field k] {X Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of k)} (g : X ⟶ Y) [AlgebraicGeometry.Etale g]
    {U : Y.Opens} {n : ℕ} (c : w624375 q U n) :
    w624375 (g ≫ q) ((TopologicalSpace.Opens.map g.base).obj U) n where
  map := morphismRestrict g U ≫ c.map
  w876678 := w268834 g c
  w790410 := w984737 g c

@[simp] theorem w624375.w309495 {k : Type u} [Field k] {X Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of k)} (g : X ⟶ Y) [AlgebraicGeometry.Etale g]
    {U : Y.Opens} {n : ℕ} (c : w624375 q U n) :
    (w624375.w784267 g c).map = morphismRestrict g U ≫ c.map := rfl

def w554720 {X Y : Scheme.{u}} (f : X ⟶ Y) (I : X.IdealSheafData) : Y.IdealSheafData :=
  sSup {J : Y.IdealSheafData | J.comap f ≤ I}

private theorem w903807 {X Y : Scheme.{u}} (f : X ⟶ Y) (I : X.IdealSheafData) :
    w554720 f I = w896909 f I :=
  le_antisymm (sSup_le fun _ w513829 => Scheme.IdealSheafData.le_map_iff_comap_le.mpr w513829)
    (le_sSup (Scheme.IdealSheafData.comap_map_le I f))

theorem w981352 (T : w933046.{u}) (w573381 : T.v225906) :
    w461099.w347473 T w573381 =
      ⨅ i : (w461099.w616451 T w573381).idx,
        w554720 (w682550.w355574 T w573381 i) ((w461099.w616451 T w573381).w083489 i) := by
  have h : ∀ i : (w461099.w616451 T w573381).idx,
      w896909 ((w461099.w616451 T w573381).ι i)
          ((w461099.w616451 T w573381).w083489 i) =
        w554720 (w682550.w355574 T w573381 i)
          ((w461099.w616451 T w573381).w083489 i) :=
    fun _ => (w903807 _ _).symm
  show (w461099.w616451 T w573381).w065798 = _
  unfold w302673.w308291.w065798
  exact iInf_congr h

theorem w685692 (T : w933046.{u}) (w573381 : T.v225906)
    (i : (w461099.w616451 T w573381).idx) :
    w461099.w347473 T w573381 ≤
      w554720 (w682550.w355574 T w573381 i) ((w461099.w616451 T w573381).w083489 i) := by
  refine le_trans (le_of_eq (w981352 T w573381)) ?_
  exact iInf_le (fun j : (w461099.w616451 T w573381).idx =>
    w554720 (w682550.w355574 T w573381 j) ((w461099.w616451 T w573381).w083489 j)) i

theorem w810836 (T : w933046.{u}) (w573381 : T.v225906)
    (i : (w461099.w616451 T w573381).idx) :
    (w461099.w347473 T w573381).comap (w682550.w355574 T w573381 i) ≤
      (w461099.w616451 T w573381).w083489 i :=
  le_trans (Scheme.IdealSheafData.comap_mono _
      ((w685692 T w573381 i).trans_eq (w903807 _ _)))
    (Scheme.IdealSheafData.comap_map_le _ _)

private theorem w482934 {X : Scheme.{u}} (U : X.Opens) :
    Set.range U.ι.base ⊆ (U : Set ↥X) :=
  (Scheme.Opens.range_ι U).subset

private theorem w713256 {W X Y Z : Scheme.{u}} (a : W ⟶ X) (b : X ⟶ Z) (a' : W ⟶ Y)
    (b' : Y ⟶ Z) (hsq : a ≫ b = a' ≫ b') (I : Z.IdealSheafData) :
    (I.comap b).comap a = (I.comap b').comap a' := by
  have h1 : (I.comap b).comap a = I.comap (a ≫ b) := by
    simp [Scheme.IdealSheafData.comap_comp]
  have h2 : (I.comap b').comap a' = I.comap (a' ≫ b') := by
    simp [Scheme.IdealSheafData.comap_comp]
  rw [h1, h2, hsq]

private theorem w315011 (T : w933046.{u}) (w573381 : T.v225906)
    (hres : ∀ i : (w461099.w616451 T w573381).idx,
      (w461099.w347473 T w573381).comap (w682550.w355574 T w573381 i) =
        (w461099.w616451 T w573381).w083489 i)
    (i : (w461099.w616451 T w573381).idx) :
    @w360251 (w461099.w679634 T w573381).scheme
        (w461099.w347473 T w573381) (w682550.w092397 T w573381 i) =
      ((w461099.w616451 T w573381).w083489 i).comap (w682550.w071428 T w573381 i).inv :=
  (w682550.w199820 T w573381 i (w461099.w347473 T w573381)).trans
    (congrArg (fun J : (w682550.w904524 T w573381 i).IdealSheafData =>
      J.comap (w682550.w071428 T w573381 i).inv) (hres i))

theorem w759994 (T : w933046.{u}) (w573381 : T.v225906)
    [AlgebraicGeometry.LocallyOfFiniteType (w461099.w679634 T w573381).w011900]
    (w926297 : w302673.w780449 T (w461099.w616451 T w573381) w573381.w921582
      (w461099.w029786 T w573381) (w461099.w821039 T))
    (hres : ∀ i : (w461099.w616451 T w573381).idx,
      (w461099.w347473 T w573381).comap (w682550.w355574 T w573381 i) =
        (w461099.w616451 T w573381).w083489 i) :
    w636910 (w461099.w679634 T w573381).base
      (w461099.w679634 T w573381).w011900 (w461099.w679634 T w573381).ideal
      (w461099.w821039 T) (w461099.w347473 T w573381) := by
  have := w573381.charZero
  have := w573381.smooth
  have := w573381.w921582
  have w669352 : AlgebraicGeometry.LocallyOfFiniteType
      (w461099.w830995 T w573381 ≫ T.w011900) :=
    (inferInstance : AlgebraicGeometry.LocallyOfFiniteType
      (w461099.w679634 T w573381).w011900)
  intro x
  obtain ⟨i, hxi⟩ := w682550.w035738 T w573381 x
  have w905891 : AlgebraicGeometry.IsAffine (w682550.w904524 T w573381 i) := w926297.w949835 i
  have w583860 : IsAffineOpen (w682550.w092397 T w573381 i) :=
    isAffineOpen_opensRange (w682550.w355574 T w573381 i)
  refine ⟨w682550.w092397 T w573381 i, w583860, hxi, ?_⟩
  have w584146 : w682550.w355574 T w573381 i ≫ w461099.w830995 T w573381 =
      ((w461099.w616451 T w573381).w187987 i).ι :=
    w244518 T.scheme (w461099.w616451 T w573381).w187987 i
  have hsub : ∀ y : ↥(w461099.w679634 T w573381).scheme,
      y ∈ (↑(w682550.w092397 T w573381 i) :
        Set ↥(w461099.w679634 T w573381).scheme) →
      (w461099.w830995 T w573381).base y ∈
        (↑((w461099.w616451 T w573381).w187987 i) : Set ↥T.scheme) := by
    intro y hy
    have hy' : y ∈ Set.range (w682550.w355574 T w573381 i).base := hy
    obtain ⟨z, rfl⟩ := hy'
    have hz : (w461099.w830995 T w573381).base ((w682550.w355574 T w573381 i).base z) =
        ((w461099.w616451 T w573381).w187987 i).ι.base z := by
      rw [← w584146]
      rfl
    rw [hz]
    exact w482934 _ ⟨z, rfl⟩
  rcases w926297.dichotomy i with ⟨hdisj, htop⟩ | ⟨n, c, j, hloc, w171211⟩
  · left
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_left]
      intro y hy hy2
      have w722886 : y ∈ w185976
          ((w461099.w029786 T w573381).comap (w461099.w830995 T w573381))
          (w461099.w821039 T) := hy
      rw [w193103 T.base T.w011900 (w461099.w830995 T w573381)
        (w461099.w029786 T w573381) (w461099.w821039 T)] at w722886
      have w159705 : (w461099.w830995 T w573381).base y ∈
          w185976 (w461099.w029786 T w573381) (w461099.w821039 T) := w722886
      exact (Set.disjoint_left.mp hdisj) w159705 (hsub y hy2)
    · rw [w315011 T w573381 hres i, htop]
      exact Scheme.IdealSheafData.comap_top _
  · right
    refine ⟨n, w682550.w633686 T w573381 i c, j, ?_, ?_⟩
    · rw [w315011 T w573381 hres i, hloc]
      exact (w682550.w377483 T w573381 i c {j}).symm
    · have w762171 : c.w230504 {j} ≤
          (w054139 T.base T.w011900 (w461099.w029786 T w573381)
            (w461099.w821039 T)).comap
            ((w461099.w616451 T w573381).w187987 i).ι := w171211
      have hmax : w054139 (w461099.w679634 T w573381).base
            (w461099.w679634 T w573381).w011900
            (w461099.w679634 T w573381).ideal (w461099.w821039 T) =
          (w054139 T.base T.w011900 (w461099.w029786 T w573381)
            (w461099.w821039 T)).comap (w461099.w830995 T w573381) :=
        w042610 T.base T.w011900 (w461099.w830995 T w573381)
          (w461099.w821039 T - 1) (w461099.w029786 T w573381)
      have h1 : (w682550.w633686 T w573381 i c).w230504 {j}
          = (c.w230504 {j}).comap (w682550.w071428 T w573381 i).inv :=
        w682550.w377483 T w573381 i c {j}
      have h2 := w713256 (w682550.w092397 T w573381 i).ι
        (w461099.w830995 T w573381)
        (w682550.w071428 T w573381 i).inv ((w461099.w616451 T w573381).w187987 i).ι
        (w682550.w858242 T w573381 i)
        (w054139 T.base T.w011900 (w461099.w029786 T w573381)
          (w461099.w821039 T))
      have h3 : (c.w230504 {j}).comap (w682550.w071428 T w573381 i).inv ≤
          ((w054139 T.base T.w011900 (w461099.w029786 T w573381)
            (w461099.w821039 T)).comap
              ((w461099.w616451 T w573381).w187987 i).ι).comap
            (w682550.w071428 T w573381 i).inv :=
        Scheme.IdealSheafData.comap_mono _ w762171
      show (w682550.w633686 T w573381 i c).w230504 {j} ≤
        w360251 (w054139 (w461099.w679634 T w573381).base
          (w461099.w679634 T w573381).w011900
          (w461099.w679634 T w573381).ideal (w461099.w821039 T))
          (w682550.w092397 T w573381 i)
      rw [hmax]
      exact (le_of_eq h1).trans (le_of_le_of_eq h3 h2.symm)

theorem w274185 (T : w933046.{u}) (w573381 : T.v225906)
    (w926297 : w302673.w780449 T (w461099.w616451 T w573381) w573381.w921582
      (w461099.w029786 T w573381) (w461099.w821039 T))
    (hres : ∀ i : (w461099.w616451 T w573381).idx,
      (w461099.w347473 T w573381).comap (w682550.w355574 T w573381 i) =
        (w461099.w616451 T w573381).w083489 i)
    (x : ↥(w461099.w679634 T w573381).scheme) :
    w914489 (w461099.w679634 T w573381).w011900
      [w461099.w347473 T w573381] x := by
  obtain ⟨i, hxi⟩ := w682550.w035738 T w573381 x
  have h1 := w682550.w199820 T w573381 i (w461099.w347473 T w573381)
  rcases w926297.dichotomy i with ⟨w025876, htop⟩ | ⟨n, c, j, hlocal, w237642⟩
  · have h2 : ((w461099.w347473 T w573381).comap (w682550.w355574 T w573381 i)).comap
        (w682550.w071428 T w573381 i).inv = ⊤ := by
      rw [hres i, htop]
      exact Scheme.IdealSheafData.comap_top _
    have key := h1.trans h2
    have w387345 : AlgebraicGeometry.Smooth (w461099.w679634 T w573381).w011900 := by
      have := w461099.w340016 T w573381
      have := w573381.smooth
      exact (inferInstance : AlgebraicGeometry.Smooth
        (w461099.w830995 T w573381 ≫ T.w011900))
    obtain ⟨U, m, hxU, hUle, -, ⟨ch⟩⟩ :=
      w575558 (w461099.w679634 T w573381).w011900 x
        (w682550.w092397 T w573381 i) hxi
    have w021265 : w360251 (w461099.w347473 T w573381) U = ⊤ := by
      apply w723250 <;> assumption
    refine w418904 ⟨U, hxU, m, ch, fun _ => none, ?_, ?_, ?_⟩
    · intro r _hr s _hs t w098450 _hst
      simp at w098450
    · intro r hr w584116
      have hr1 : r < 1 := by simpa using hr
      have hr0 : r = 0 := by omega
      subst hr0
      exact w021265
    · intro r _hr t w098450
      simp at w098450
  · have h2 : ((w461099.w347473 T w573381).comap (w682550.w355574 T w573381 i)).comap
        (w682550.w071428 T w573381 i).inv = (w682550.w633686 T w573381 i c).w230504 {j} := by
      rw [hres i, hlocal, w682550.w377483]
    have key := h1.trans h2
    refine w418904
      ⟨w682550.w092397 T w573381 i, hxi, n, w682550.w633686 T w573381 i c, fun _ => some j,
        ?_, ?_, ?_⟩
    · intro r hr s hs t w154942 _hst
      have hr1 : r < 1 := by simpa using hr
      have hs1 : s < 1 := by simpa using hs
      omega
    · intro r _hr hnone
      simp at hnone
    · intro r hr t w098450
      have hr1 : r < 1 := by simpa using hr
      have hr0 : r = 0 := by omega
      subst hr0
      obtain rfl : j = t := Option.some.inj w098450
      exact key

theorem w344590 (T : w933046.{u}) (w573381 : T.v225906)
    (w926297 : w302673.w780449 T (w461099.w616451 T w573381) w573381.w921582
      (w461099.w029786 T w573381) (w461099.w821039 T))
    (hres : ∀ i : (w461099.w616451 T w573381).idx,
      (w461099.w347473 T w573381).comap (w682550.w355574 T w573381 i) =
        (w461099.w616451 T w573381).w083489 i)
    (w387345 : w208929 (w461099.w679634 T w573381).w011900
      (w461099.w347473 T w573381)) :
    w059955 (w461099.w679634 T w573381).w011900
      [w461099.w347473 T w573381] := by
  refine (w992416 _ _).mpr
    ⟨?_, fun x => w274185 T w573381 w926297 hres x⟩
  intro D hD
  have hD' : D = w461099.w347473 T w573381 := List.mem_singleton.mp hD
  subst hD'
  exact w387345

end w947660

end
