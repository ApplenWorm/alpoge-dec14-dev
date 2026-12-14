import Mathlib
import R.M92452
import R.M94334
import R.M25534
import R.M61719
import R.M43716
import R.M86799
import R.M97060
import R.M17658
import R.M21671
import R.M18840
import R.M10459
import R.M91027
import R.M17238
import R.M29989
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace w947660

namespace w302673

namespace w308291

variable {T : w933046.{u}}

abbrev w189907 (D : w308291 T) (i : D.idx) : Scheme.{u} := (D.w187987 i).toScheme

abbrev w415246 (D : w308291 T) (i : D.idx) : D.w189907 i ⟶ D.v333875 :=
  Sigma.ι (fun j : D.idx => (D.w187987 j).toScheme) i

theorem w938916 (D : w308291 T) (i : D.idx) :
    IsOpenImmersion (D.w415246 i) := by
  show IsOpenImmersion (Sigma.ι (fun j : D.idx => (D.w187987 j).toScheme) i)
  infer_instance

instance w390797 (D : w308291 T) (i : D.idx) :
    IsOpenImmersion (D.w415246 i) :=
  w938916 D i

theorem w215674 (D : w308291 T) (i : D.idx) :
    IsClosedImmersion (D.w415246 i) := by
  show IsClosedImmersion (Sigma.ι (fun j : D.idx => (D.w187987 j).toScheme) i)
  infer_instance

instance w580250 (D : w308291 T) (i : D.idx) :
    IsClosedImmersion (D.w415246 i) :=
  w215674 D i

theorem w169345 (D : w308291 T) (i : D.idx) :
    QuasiCompact (D.w415246 i) := by
  show QuasiCompact (Sigma.ι (fun j : D.idx => (D.w187987 j).toScheme) i)
  infer_instance

instance w148579 (D : w308291 T) (i : D.idx) :
    QuasiCompact (D.w415246 i) :=
  w169345 D i

theorem w556927 (D : w308291 T) (i : D.idx) :
    D.w415246 i ≫ D.w463622 = (D.w187987 i).ι := by
  exact w244518 T.scheme D.w187987 i

theorem w887909 (D : w308291 T) (i : D.idx) {Z : Scheme.{u}}
    (h : T.scheme ⟶ Z) :
    D.w415246 i ≫ D.w463622 ≫ h = (D.w187987 i).ι ≫ h := by
  exact w961562 T.scheme D.w187987 i h

theorem w716700 (D : w308291 T) (i : D.idx) (y : D.w189907 i) :
    D.w463622.base ((D.w415246 i).base y) ∈ D.w187987 i := by
  have hmem : D.w463622.base ((D.w415246 i).base y) ∈ Set.range (D.w187987 i).ι.base := by
    rw [← w556927 D i]
    exact ⟨y, rfl⟩
  rw [Scheme.Opens.range_ι] at hmem
  exact hmem

private theorem w076459 (D : w308291 T) (i : D.idx) :
    (w896909 (D.w415246 i) (D.w083489 i)).comap (D.w415246 i) = D.w083489 i :=
  w947660.w255225 (D.w083489 i) (D.w415246 i)

private theorem w870540 {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f]
    (I : X.IdealSheafData) : w896909 f I = Scheme.Hom.ker (I.subschemeι ≫ f) := rfl

private theorem w749118 (Z : Scheme.{u}) :
    Subsingleton ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens))) := by
  have ht : CategoryTheory.Limits.IsTerminal (Z.presheaf.obj (Opposite.op (⊥ : Z.Opens))) :=
    TopCat.Sheaf.isTerminalOfEmpty Z.sheaf
  refine ⟨fun a b => ?_⟩
  have h := ht.hom_ext
    (CommRingCat.ofHom (RingHom.fst ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens)))
      ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens)))))
    (CommRingCat.ofHom (RingHom.snd ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens)))
      ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens)))))
  exact congrArg (fun m => (CommRingCat.Hom.hom m) (a, b)) h

private theorem w363171 {Y Z : Scheme.{u}} (g : Z ⟶ Y) [QuasiCompact g]
    (U : Y.affineOpens) (hdisj : ∀ z : ↥Z, g.base z ∉ (U.1 : Set ↥Y)) :
    (Scheme.Hom.ker g).ideal U = ⊤ := by
  have hempty : g ⁻¹ᵁ U.1 = ⊥ := by
    refine TopologicalSpace.Opens.ext ?_
    rw [TopologicalSpace.Opens.coe_bot]
    refine Set.eq_empty_iff_forall_notMem.mpr fun z hz => ?_
    exact hdisj z hz
  have hsub : Subsingleton ↥(Z.presheaf.obj (Opposite.op (g ⁻¹ᵁ U.1))) := by
    rw [hempty]
    exact w749118 Z
  rw [Scheme.Hom.ker_apply]
  refine (Ideal.eq_top_iff_one _).mpr ?_
  rw [RingHom.mem_ker, map_one]
  exact Subsingleton.elim _ _

private theorem w388418 (D : w308291 T) {i j : D.idx} (hij : j ≠ i)
    (W : D.v333875.Opens) (hW : IsAffineOpen W)
    (hsub : ∀ y ∈ (W : Set ↥D.v333875), y ∈ Set.range (D.w415246 i).base) :
    (w896909 (D.w415246 j) (D.w083489 j)).ideal ⟨W, hW⟩ = ⊤ := by
  rw [w870540]
  refine w363171 ((D.w083489 j).subschemeι ≫ D.w415246 j) ⟨W, hW⟩ ?_
  intro z hz
  obtain ⟨v, w573381⟩ := hsub _ hz
  have hcomp : ((D.w083489 j).subschemeι ≫ D.w415246 j).base z
      = (D.w415246 j).base ((D.w083489 j).subschemeι.base z) := rfl
  exact w547532 (fun t : D.idx => (D.w187987 t).toScheme) hij
    ((D.w083489 j).subschemeι.base z) v (hcomp.symm.trans w573381.symm)

theorem w473708 (D : w308291 T) (i : D.idx) :
    D.w065798.comap (D.w415246 i) = D.w083489 i := by
  have w066773 : D.w065798
      = ⨅ j : D.idx, w896909 (D.w415246 j) (D.w083489 j) := rfl
  refine le_antisymm ?_ ?_
  · rw [w066773]
    exact le_trans (Scheme.IdealSheafData.comap_mono (D.w415246 i) (iInf_le _ i))
      (le_of_eq (w076459 D i))
  · rw [Scheme.IdealSheafData.le_def]
    intro V
    have hW : IsAffineOpen ((D.w415246 i) ''ᵁ V.1) :=
      V.2.image_of_isOpenImmersion (D.w415246 i)
    have hle : V.1 ≤ (D.w415246 i) ⁻¹ᵁ ((D.w415246 i) ''ᵁ V.1) := fun x hx => ⟨x, hx, rfl⟩
    have hsub : ∀ y ∈ ((((D.w415246 i) ''ᵁ V.1) : D.v333875.Opens) : Set ↥D.v333875),
        y ∈ Set.range (D.w415246 i).base := by
      rintro y ⟨v, w573381, rfl⟩
      exact ⟨v, rfl⟩
    have h1 := Scheme.IdealSheafData.w513275 D.w065798 (D.w415246 i)
      ⟨_, hW⟩ V hle
    have h2 := Scheme.IdealSheafData.w513275
      (w896909 (D.w415246 i) (D.w083489 i)) (D.w415246 i) ⟨_, hW⟩ V hle
    have h3 : D.w065798.ideal ⟨_, hW⟩
        = (w896909 (D.w415246 i) (D.w083489 i)).ideal ⟨_, hW⟩ := by
      rw [w066773]
      simp only [Scheme.IdealSheafData.ideal_iInf, iInf_apply]
      refine le_antisymm (iInf_le _ i) (le_iInf fun j => ?_)
      by_cases hj : j = i
      · rw [hj]
      · rw [w388418 D hj _ hW hsub]
        exact le_top
    have h4 : (D.w065798.comap (D.w415246 i)).ideal V = (D.w083489 i).ideal V := by
      rw [h1, h3, ← h2, w076459 D i]
    exact le_of_eq h4.symm

abbrev w615074 (D : w308291 T) (i : D.idx) : D.v333875.Opens :=
  (D.w415246 i).opensRange

theorem w304625 (D : w308291 T) (i : D.idx) :
    Set.range (D.w415246 i).base = Set.range (D.w615074 i).ι.base :=
  (Scheme.Opens.range_ι (D.w615074 i)).symm

abbrev w933003 (D : w308291 T) (i : D.idx) :
    D.w189907 i ≅ (D.w615074 i).toScheme :=
  IsOpenImmersion.isoOfRangeEq (D.w415246 i) (D.w615074 i).ι (w304625 D i)

theorem w970936 (D : w308291 T) (i : D.idx) :
    (D.w933003 i).hom ≫ (D.w615074 i).ι = D.w415246 i := by
  show (IsOpenImmersion.isoOfRangeEq (D.w415246 i) (D.w615074 i).ι
      (w304625 D i)).hom ≫ (D.w615074 i).ι = D.w415246 i
  simp

theorem w712041 (D : w308291 T) (i : D.idx) :
    (D.w615074 i).ι ≫ D.w463622 = (D.w933003 i).inv ≫ (D.w187987 i).ι := by
  have h : (D.w933003 i).inv ≫ D.w415246 i = (D.w615074 i).ι := by
    simp [w308291.w933003]
  rw [← h, Category.assoc, w556927]

theorem w531592 (D : w308291 T) (x : ↥D.v333875) :
    ∃ (i : D.idx) (y : D.w189907 i), (D.w415246 i).base y = x := by
  obtain ⟨⟨i, y⟩, hx⟩ := (sigmaMk fun j : D.idx => (D.w187987 j).toScheme).surjective x
  refine ⟨i, y, ?_⟩
  show (Sigma.ι (fun j : D.idx => (D.w187987 j).toScheme) i).base y = x
  simpa using hx

theorem w930951 (D : w308291 T) (x : ↥D.v333875) :
    ∃ i : D.idx, x ∈ D.w615074 i := by
  have hsurj : Function.Surjective ⇑(sigmaMk fun j : D.idx => (D.w187987 j).toScheme) :=
    (sigmaMk fun j : D.idx => (D.w187987 j).toScheme).surjective
  obtain ⟨⟨i, y⟩, hx⟩ := hsurj x
  have hx' : (Sigma.ι (fun j : D.idx => (D.w187987 j).toScheme) i).base y = x := by
    simpa using hx
  refine ⟨i, ?_⟩
  have hmem : x ∈ Set.range (D.w415246 i).base := ⟨y, hx'⟩
  exact hmem

theorem w157209 (D : w308291 T) (i : D.idx) (h : IsAffineOpen (D.w187987 i)) :
    IsAffineOpen (D.w615074 i) := by
  have hA : IsAffine ((D.w187987 i).toScheme) := h
  have hO : IsOpenImmersion (D.w415246 i) := w938916 D i
  exact isAffineOpen_opensRange (D.w415246 i)

theorem w182348 (D : w308291 T) (i : D.idx) (J : D.v333875.IdealSheafData) :
    w360251 J (D.w615074 i) = (J.comap (D.w415246 i)).comap (D.w933003 i).inv := by
  have h : (D.w933003 i).inv ≫ D.w415246 i = (D.w615074 i).ι := by
    simp [w308291.w933003]
  rw [w830706, ← Scheme.IdealSheafData.comap_comp, h]

theorem w521422 (D : w308291 T) (i : D.idx) :
    w360251 D.w065798 (D.w615074 i) =
      (D.w083489 i).comap (D.w933003 i).inv := by
  rw [w182348 D i D.w065798, w473708 D i]

theorem w783775 (D : w308291 T) :
    D.w065798 = ⨅ i : D.idx, w896909 (D.w415246 i) (D.w083489 i) :=
  rfl

theorem w016497 (D : w308291 T) (i : D.idx) :
    D.w065798 ≤ w896909 (D.w415246 i) (D.w083489 i) := by
  rw [w783775]
  exact iInf_le _ i

theorem w131553 (D : w308291 T) :
    w266125.w976215 D.w463622 := by
  intro x
  obtain ⟨i, hi⟩ := D.w930951 x
  refine ⟨D.w615074 i, hi, ?_⟩
  rw [w712041 D i]
  infer_instance

theorem w175619 (D : w308291 T) (i : D.idx)
    (J : T.scheme.IdealSheafData) :
    w360251 (J.comap D.w463622) (D.w615074 i) =
      (w360251 J (D.w187987 i)).comap (D.w933003 i).inv := by
  rw [w830706, w830706, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, w712041]

private theorem w428135 (D : w308291 T) (i : D.idx) {n : ℕ}
    (c : w624375 T.w011900 (D.w187987 i) n) :
    ((D.w933003 i).inv ≫ c.map) ≫ w382548 T.base n =
      (D.w615074 i).ι ≫ (D.w463622 ≫ T.w011900) := by
  rw [Category.assoc, c.w876678, ← Category.assoc, ← w712041,
    Category.assoc]

private theorem w102803 (D : w308291 T) (i : D.idx) {n : ℕ}
    (c : w624375 T.w011900 (D.w187987 i) n) :
    Etale ((D.w933003 i).inv ≫ c.map) := by
  have h1 : Etale c.map := c.w790410
  have h2 : IsIso ((D.w933003 i).inv) := inferInstance
  have h3 : IsOpenImmersion ((D.w933003 i).inv) := inferInstance
  have h4 : Etale ((D.w933003 i).inv) := inferInstance
  infer_instance

def w286156 (D : w308291 T) (i : D.idx) {n : ℕ}
    (c : w624375 T.w011900 (D.w187987 i) n) :
    w624375 (D.w463622 ≫ T.w011900) (D.w615074 i) n where
  map := (D.w933003 i).inv ≫ c.map
  w876678 := w428135 D i c
  w790410 := w102803 D i c

theorem w155757 (D : w308291 T) (i : D.idx) {n : ℕ}
    (c : w624375 T.w011900 (D.w187987 i) n) :
    (D.w286156 i c).map = (D.w933003 i).inv ≫ c.map := rfl

theorem w934427 (D : w308291 T) (i : D.idx) {n : ℕ}
    (c : w624375 T.w011900 (D.w187987 i) n) (S : Finset (Fin n)) :
    (D.w286156 i c).w230504 S = (c.w230504 S).comap (D.w933003 i).inv := by
  rw [w624375.w165618, w624375.w165618, w155757,
    ← Scheme.IdealSheafData.comap_comp]

private theorem w500413 {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (hinj : Function.Injective φ) (hsurj : Function.Surjective φ)
    {I I' : Ideal A} (h : Ideal.map φ I = Ideal.map φ I') : I = I' := by
  ext x
  constructor
  · intro hx
    have hmem : φ x ∈ Ideal.map φ I' := by
      rw [← h]
      exact Ideal.mem_map_of_mem φ hx
    obtain ⟨a, ha, hax⟩ := (Ideal.mem_map_iff_of_surjective (f := φ) hsurj).mp hmem
    have w086290 : a = x := hinj hax
    rw [w086290] at ha
    exact ha
  · intro hx
    have hmem : φ x ∈ Ideal.map φ I := by
      rw [h]
      exact Ideal.mem_map_of_mem φ hx
    obtain ⟨a, ha, hax⟩ := (Ideal.mem_map_iff_of_surjective (f := φ) hsurj).mp hmem
    have w086290 : a = x := hinj hax
    rw [w086290] at ha
    exact ha

private theorem w030167 {X : Scheme.{u}} (V : X.Opens) :
    (⊤ : V.toScheme.Opens) ≤ (TopologicalSpace.Opens.map V.ι.base).obj V := by
  intro y _
  exact y.2

private theorem w526709 {X : Scheme.{u}} (V : X.Opens) :
    V.ι.appLE V ⊤ (w030167 V) = V.topIso.inv := by
  simp
  rfl

private theorem w878058 {X : Scheme.{u}} {I J : X.IdealSheafData}
    (V : X.Opens) (hV : IsAffineOpen V) (h : I.comap V.ι = J.comap V.ι) :
    I.ideal ⟨V, hV⟩ = J.ideal ⟨V, hV⟩ := by
  have : IsAffine V.toScheme := hV
  have w593734 := Scheme.IdealSheafData.w513275 I V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ (w030167 V)
  have w362322 := Scheme.IdealSheafData.w513275 J V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ (w030167 V)
  rw [h] at w593734
  have hinj : Function.Injective
      (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (w030167 V))) := by
    rw [w526709 V]
    exact V.topIso.symm.commRingCatIsoToRingEquiv.injective
  have hsurj : Function.Surjective
      (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (w030167 V))) := by
    rw [w526709 V]
    exact V.topIso.symm.commRingCatIsoToRingEquiv.surjective
  exact w500413 _ hinj hsurj (w593734.symm.trans w362322)

private theorem w777058 {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens)
    (hU : iSup U = ⊤) {I J : X.IdealSheafData}
    (h : ∀ i : ι, I.comap (U i).ι = J.comap (U i).ι) : I = J := by
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (ι := {W : X.affineOpens // ∃ i : ι, (W.1 : X.Opens) ≤ U i})
    (fun W => W.1) ?_ ?_
  · rw [eq_top_iff]
    intro x _
    have hx : x ∈ iSup U := by
      rw [hU]
      trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    obtain ⟨V, hV, hxV, hVU⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hi
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, i, hVU⟩, hxV⟩
  · rintro ⟨⟨W, hW⟩, i, hWU⟩
    refine w878058 W hW ?_
    have e1 : I.comap W.ι = (I.comap (U i).ι).comap (X.homOfLE hWU) := by
      rw [← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]
    have e2 : J.comap W.ι = (J.comap (U i).ι).comap (X.homOfLE hWU) := by
      rw [← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]
    rw [e1, e2, h i]

theorem w476081 (D : w308291 T) {J J' : D.v333875.IdealSheafData}
    (h : ∀ i : D.idx, J.comap (D.w415246 i) = J'.comap (D.w415246 i)) : J = J' := by
  refine w777058 (fun i : D.idx => D.w615074 i) ?_ ?_
  · rw [eq_top_iff]
    intro x _
    obtain ⟨i, hi⟩ := D.w930951 x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  · intro i
    have h1 := w182348 D i J
    have h2 := w182348 D i J'
    rw [h i] at h1
    exact h1.trans h2.symm

private theorem w312985 {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (hinj : Function.Injective φ) (hsurj : Function.Surjective φ)
    {I I' : Ideal A} (h : Ideal.map φ I ≤ Ideal.map φ I') : I ≤ I' := by
  intro a ha
  have h1 : φ a ∈ Ideal.map φ I' := h (Ideal.mem_map_of_mem φ ha)
  obtain ⟨b, hb, hba⟩ := (Ideal.mem_map_iff_of_surjective (f := φ) hsurj).mp h1
  have w468421 : b = a := hinj hba
  rwa [w468421] at hb

private theorem w881793 {Y : Scheme.{u}} {J J' : Y.IdealSheafData}
    (V : Y.Opens) (hV : IsAffineOpen V) (h : J.comap V.ι ≤ J'.comap V.ι) :
    J.ideal ⟨V, hV⟩ ≤ J'.ideal ⟨V, hV⟩ := by
  have : IsAffine V.toScheme := hV
  have w456038 := Scheme.IdealSheafData.w513275 J V.ι ⟨V, hV⟩
    ⟨⊤, isAffineOpen_top V.toScheme⟩ (w030167 V)
  have w475049 := Scheme.IdealSheafData.w513275 J' V.ι ⟨V, hV⟩
    ⟨⊤, isAffineOpen_top V.toScheme⟩ (w030167 V)
  have hle := Scheme.IdealSheafData.le_def.mp h ⟨⊤, isAffineOpen_top V.toScheme⟩
  rw [w456038, w475049, w526709 V] at hle
  have hinj : Function.Injective (CommRingCat.Hom.hom V.topIso.inv) :=
    V.topIso.symm.commRingCatIsoToRingEquiv.injective
  have hsurj : Function.Surjective (CommRingCat.Hom.hom V.topIso.inv) :=
    V.topIso.symm.commRingCatIsoToRingEquiv.surjective
  exact w312985 _ hinj hsurj hle

private theorem w499758 {Y : Scheme.{u}} {J J' : Y.IdealSheafData}
    (V : ↥Y → Y.Opens) (hmem : ∀ y : ↥Y, y ∈ V y)
    (hloc : ∀ (y : ↥Y) (W : Y.Opens) (hW : IsAffineOpen W), W ≤ V y →
      J.ideal ⟨W, hW⟩ ≤ J'.ideal ⟨W, hW⟩) :
    J ≤ J' := by
  have key : J ⊓ J' = J := by
    refine Scheme.IdealSheafData.ext_of_iSup_eq_top
      (ι := {W : Y.affineOpens // ∃ y : ↥Y, (W.1 : Y.Opens) ≤ V y})
      (fun W => W.1) ?_ ?_
    · rw [eq_top_iff]
      intro x _
      obtain ⟨W, hW, hxW, hWV⟩ :=
        TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens (hmem x)
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨W, hW⟩, x, hWV⟩, hxW⟩
    · rintro ⟨⟨W, hW⟩, y, hWV⟩
      show (J ⊓ J').ideal ⟨W, hW⟩ = J.ideal ⟨W, hW⟩
      simp only [Scheme.IdealSheafData.ideal_inf, Pi.inf_apply, inf_eq_left]
      exact hloc y W hW hWV
  exact inf_eq_left.mp key

theorem w177587 (D : w308291 T) {J J' : D.v333875.IdealSheafData}
    (h : ∀ i : D.idx, J.comap (D.w415246 i) ≤ J'.comap (D.w415246 i)) : J ≤ J' := by
  classical
  choose w187273 w932309 using D.w930951
  refine w499758 (fun y => D.w615074 (w187273 y)) w932309 ?_
  intro y W hW w571209
  refine w881793 W hW ?_
  have hrange : Set.range W.ι.base ⊆ Set.range (D.w415246 (w187273 y)).base := by
    rw [Scheme.Opens.range_ι, w304625 D (w187273 y), Scheme.Opens.range_ι]
    exact w571209
  have hg : IsOpenImmersion.lift (D.w415246 (w187273 y)) W.ι hrange ≫ D.w415246 (w187273 y)
      = W.ι :=
    IsOpenImmersion.lift_fac (D.w415246 (w187273 y)) W.ι hrange
  have e1 : J.comap W.ι
      = (J.comap (D.w415246 (w187273 y))).comap
        (IsOpenImmersion.lift (D.w415246 (w187273 y)) W.ι hrange) := by
    rw [← Scheme.IdealSheafData.comap_comp, hg]
  have e2 : J'.comap W.ι
      = (J'.comap (D.w415246 (w187273 y))).comap
        (IsOpenImmersion.lift (D.w415246 (w187273 y)) W.ι hrange) := by
    rw [← Scheme.IdealSheafData.comap_comp, hg]
  rw [e1, e2]
  exact Scheme.IdealSheafData.comap_mono _ (h (w187273 y))

theorem w052543 (D : w308291 T) : Etale D.w463622 := by
  exact w064621 T.scheme D.w187987

instance w603677 (D : w308291 T) : Etale D.w463622 :=
  w052543 D

theorem w896353 (D : w308291 T) : Smooth D.w463622 := by
  have het : Etale D.w463622 := w052543 D
  infer_instance

instance w284435 (D : w308291 T) : Smooth D.w463622 :=
  w896353 D

theorem w982191 (D : w308291 T) : Flat D.w463622 := by
  have he : Etale D.w463622 := w052543 D
  have hs : Smooth D.w463622 := inferInstance
  infer_instance

theorem w801986 (D : w308291 T) : LocallyOfFiniteType D.w463622 := by
  exact w235089 T.scheme D.w187987

instance w375768 (D : w308291 T) : LocallyOfFiniteType D.w463622 :=
  w801986 D

theorem w730185 (D : w308291 T) (h : iSup D.w187987 = ⊤) :
    Surjective D.w463622 := by
  exact w763726 T.scheme D.w187987 h

theorem w520761 (D : w308291 T) (h : ∀ i : D.idx, IsAffineOpen (D.w187987 i)) :
    IsAffine D.v333875 := by
  exact w288151 T.scheme D.w187987 h

private theorem w922318 (k : Type u) [Field k] :
    Subsingleton ↥(Spec (CommRingCat.of k)) :=
  inferInstanceAs (Subsingleton (PrimeSpectrum k))

theorem w040328 (D : w308291 T)
    (h : ∀ i : D.idx, IsAffineOpen (D.w187987 i)) :
    QuasiCompact (D.w463622 ≫ T.w011900) := by
  have w718637 : IsAffine D.v333875 := w520761 D h
  have hcs : CompactSpace ↥D.v333875 := inferInstance
  have hsub : Subsingleton ↥(Spec (CommRingCat.of T.base)) := w922318 T.base
  exact AlgebraicGeometry.w375541
    (D.w463622 ≫ T.w011900)

theorem w233752 (D : w308291 T)
    (h : ∀ i : D.idx, ∃ (n : ℕ) (c : w624375 T.w011900 (D.w187987 i) n),
      D.w083489 i = ⊤ ∨ ∃ j : Fin n, D.w083489 i = c.w230504 {j}) :
    w208929 (D.w463622 ≫ T.w011900) D.w065798 := by
  refine w947660.w426211 D.w065798 ?_
  intro x
  obtain ⟨i, hi⟩ := D.w930951 x
  obtain ⟨n, c, hc⟩ := h i
  refine ⟨D.w615074 i, hi, n, D.w286156 i c, ?_⟩
  rcases hc with htop | ⟨j, hj⟩
  · left
    rw [w521422 D i, htop]
    simp
  · right
    refine ⟨j, ?_⟩
    rw [w521422 D i, hj]
    exact (w934427 D i c {j}).symm

theorem w995428 (D : w308291 T)
    (halt : ∀ i : D.idx, D.w083489 i = ⊤ ∨
      ∃ (n : ℕ) (c : w624375 T.w011900 (D.w187987 i) n) (j : Fin n),
        D.w083489 i = c.w230504 {j})
    (w003287 : ∀ i : D.idx, ∃ n : ℕ, Nonempty (w624375 T.w011900 (D.w187987 i) n)) :
    w208929 (D.w463622 ≫ T.w011900) D.w065798 := by
  refine w233752 D ?_
  intro i
  rcases halt i with htop | ⟨n, c, j, hj⟩
  · obtain ⟨m, ⟨c⟩⟩ := w003287 i
    exact ⟨m, c, Or.inl htop⟩
  · exact ⟨n, c, Or.inr ⟨j, hj⟩⟩

private theorem w237786 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [H : IsOpenImmersion f] : Function.Injective ⇑f.base := H.base_open.injective

private theorem w786388 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [H : IsOpenImmersion f] : IsOpenMap ⇑f.base := H.base_open.isOpenMap

private theorem w620666 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [H : IsOpenImmersion f] : IsOpen (Set.range ⇑f.base) := H.base_open.isOpen_range

private theorem w594500 {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (hinj : Function.Injective f) (hopen : IsOpenMap f)
    {A : Set α} (hA : IsClosed A) : closure (f '' A) ∩ Set.range f ⊆ f '' A := by
  rintro x ⟨hxc, y, rfl⟩
  by_contra hx
  have hyA : y ∈ Aᶜ := fun hy => hx ⟨y, hy, rfl⟩
  obtain ⟨w, ⟨a, ha, w741467⟩, ⟨b, hb, hfb⟩⟩ :=
    mem_closure_iff.mp hxc (f '' Aᶜ) (hopen _ hA.isOpen_compl) ⟨y, hyA, rfl⟩
  have hab : a = b := hinj (w741467.trans hfb.symm)
  rw [hab] at ha
  exact ha hb

private theorem w274541 {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (hinj : Function.Injective f) (hopen : IsOpenMap f)
    {A B : Set α} (hB : IsClosed B) (h : closure (f '' A) ⊆ closure (f '' B)) :
    f '' A ⊆ f '' B := by
  rintro p ⟨a, ha, rfl⟩
  exact w594500 hinj hopen hB ⟨h (subset_closure ⟨a, ha, rfl⟩), a, rfl⟩

private theorem w526480 {Y X P : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [TopologicalSpace P] {g : Y → X} {φ : P → Y} {ψ : P → X}
    (hcomp : ∀ x, g (φ x) = ψ x) (w686514 : IsClosed (Set.range φ))
    (w270272 : IsOpen (Set.range φ)) (w525378 : Continuous φ)
    (w680781 : Function.Injective ψ) (w899325 : IsOpenMap ψ)
    {Z Z' : Set Y} (w512847 : IsClosed Z) (hZ' : IsClosed Z') (hirr : IsIrreducible Z')
    {z : Y} (w266801 : z ∈ Z') (w138866 : z ∈ Set.range φ)
    (hsub : Z ⊆ Z') (heq : closure (g '' Z) = closure (g '' Z')) : Z = Z' := by
  have w957285 : Z' ⊆ Set.range φ := by
    by_contra hcon
    obtain ⟨w, w994038, hwP⟩ := Set.not_subset.mp hcon
    obtain ⟨q, -, w094685, w423175⟩ := hirr.isPreirreducible (Set.range φ) (Set.range φ)ᶜ w270272
      w686514.isOpen_compl ⟨z, w266801, w138866⟩ ⟨w, w994038, hwP⟩
    exact w423175 w094685
  have w323015 : Z ⊆ Set.range φ := hsub.trans w957285
  have w181097 : φ '' (φ ⁻¹' Z) = Z := Set.image_preimage_eq_of_subset w323015
  have w705760 : φ '' (φ ⁻¹' Z') = Z' := Set.image_preimage_eq_of_subset w957285
  have w102701 : ∀ S : Set P, g '' (φ '' S) = ψ '' S := by
    intro S
    rw [← Set.image_comp]
    exact Set.image_congr fun a _ => hcomp a
  have h1 : closure (ψ '' (φ ⁻¹' Z)) = closure (ψ '' (φ ⁻¹' Z')) := by
    rw [← w102701 (φ ⁻¹' Z), ← w102701 (φ ⁻¹' Z'), w181097, w705760]
    exact heq
  have w036682 : ψ '' (φ ⁻¹' Z) = ψ '' (φ ⁻¹' Z') :=
    Set.Subset.antisymm
      (w274541 w680781 w899325 (hZ'.preimage w525378) h1.le)
      (w274541 w680781 w899325 (w512847.preimage w525378) h1.ge)
  have w188998 : φ ⁻¹' Z = φ ⁻¹' Z' := Set.image_injective.mpr w680781 w036682
  rw [← w181097, ← w705760, w188998]

private theorem w521874 {a b : WithBot ℕ∞} (hab : a ≤ b) (hb : b < ⊤) :
    w829270 a ≤ w829270 b := by
  rcases eq_or_ne a ⊥ with ha | ha
  · rw [ha, w496210]
    exact Nat.zero_le _
  · obtain ⟨n, rfl⟩ := WithBot.ne_bot_iff_exists.mp ha
    have w156631 : b ≠ ⊥ := by
      intro w055743
      rw [w055743, le_bot_iff] at hab
      exact ha hab
    obtain ⟨m, rfl⟩ := WithBot.ne_bot_iff_exists.mp w156631
    have hmn : n ≤ m := WithBot.coe_le_coe.mp hab
    have w900614 : m ≠ ⊤ := by
      intro hm
      rw [hm] at hb
      simp at hb
    rw [w472781, w472781]
    exact Nat.add_le_add_right (ENat.toNat_le_toNat hmn w900614) 1

theorem w621443 (D : w308291 T) (h : topologicalKrullDim ↥T.scheme < ⊤) :
    w217395 D.v333875 ≤ w217395 T.scheme := by
  have w453312 : topologicalKrullDim ↥D.v333875 ≤ topologicalKrullDim ↥T.scheme := by
    show Order.krullDim (TopologicalSpace.IrreducibleCloseds ↥D.v333875) ≤
      Order.krullDim (TopologicalSpace.IrreducibleCloseds ↥T.scheme)
    refine Order.krullDim_le_of_strictMono
      (fun Z => ⟨closure (⇑D.w463622.base '' (Z : Set ↥D.v333875)),
        IsIrreducible.closure
          (Z.2.image ⇑D.w463622.base
            (TopCat.Hom.hom D.w463622.base).continuous.continuousOn),
        isClosed_closure⟩) ?_
    intro Z Z' hlt
    have hsub : (Z : Set ↥D.v333875) ⊆ (Z' : Set ↥D.v333875) := SetLike.coe_subset_coe.mpr hlt.le
    have w872893 : ⇑D.w463622.base '' (Z : Set ↥D.v333875) ⊆
        ⇑D.w463622.base '' (Z' : Set ↥D.v333875) := by
      rintro p ⟨a, ha, rfl⟩
      exact ⟨a, hsub ha, rfl⟩
    refine lt_of_le_of_ne (SetLike.coe_subset_coe.mp (closure_mono w872893)) (fun w214820 => ?_)
    have w005232 : closure (⇑D.w463622.base '' (Z : Set ↥D.v333875))
        = closure (⇑D.w463622.base '' (Z' : Set ↥D.v333875)) :=
      congrArg (fun W : TopologicalSpace.IrreducibleCloseds ↥T.scheme =>
        (W : Set ↥T.scheme)) w214820
    have w563623 : IsIrreducible (Z' : Set ↥D.v333875) := Z'.2
    obtain ⟨z, w266801⟩ := w563623.nonempty
    obtain ⟨i, y, hy⟩ := D.w531592 z
    have hclosed : IsClosed (Set.range ⇑(D.w415246 i).base) :=
      w947660.w285276 ..
    have hcomp : ∀ x : ↥(D.w189907 i),
        ⇑D.w463622.base (⇑(D.w415246 i).base x) = ⇑(D.w187987 i).ι.base x := fun x =>
      congrArg (fun f : D.w189907 i ⟶ T.scheme => ⇑f.base x) (w556927 D i)
    have w517611 : (Z : Set ↥D.v333875) = (Z' : Set ↥D.v333875) :=
      w526480 (g := ⇑D.w463622.base) (φ := ⇑(D.w415246 i).base)
        (ψ := ⇑(D.w187987 i).ι.base) hcomp hclosed
        (w620666 (D.w415246 i))
        (TopCat.Hom.hom (D.w415246 i).base).continuous
        (w237786 (D.w187987 i).ι)
        (w786388 (D.w187987 i).ι)
        Z.3 Z'.3 w563623 w266801 ⟨y, hy⟩ hsub w005232
    exact hlt.ne (SetLike.coe_injective w517611)
  rw [w778006, w778006]
  exact w521874 w453312 h

end w308291

end w302673

end w947660

end
