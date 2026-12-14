import Mathlib
import R.M25534
import R.M43716
import R.M66304
import R.M97060
import R.M17658
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

def w913502 {Y : Scheme.{u}} (F T : Y.IdealSheafData) : (T.subscheme).Opens :=
  T.subschemeι ⁻¹ᵁ F.support.compl

theorem w328844 {Y : Scheme.{u}} (F T : Y.IdealSheafData) :
    ((w913502 F T : (T.subscheme).Opens) : Set (T.subscheme)) =
      ⇑T.subschemeι.base ⁻¹' ((F.support.compl : Y.Opens) : Set Y) := rfl

def w222195 {Y : Scheme.{u}} (F T : Y.IdealSheafData) :
    (w913502 F T).toScheme ⟶ Y :=
  Scheme.Opens.ι (w913502 F T) ≫ T.subschemeι

theorem w348406 {Y : Scheme.{u}} (F T : Y.IdealSheafData) :
    w222195 F T = Scheme.Opens.ι (w913502 F T) ≫ T.subschemeι := rfl

def v243604 {Y : Scheme.{u}} (F T : Y.IdealSheafData) : Y.IdealSheafData :=
  (w222195 F T).ker

theorem w225157 {Y : Scheme.{u}} (F T : Y.IdealSheafData) :
    v243604 F T = (w222195 F T).ker := rfl

theorem w853414 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) :
    w547425 π Z D = w222195 (Z.comap π) (D.comap π) := rfl

theorem w024923 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z D : X.IdealSheafData) :
    w138317 π Z D = v243604 (Z.comap π) (D.comap π) := rfl

private theorem w282118 {Y : Scheme.{u}} (F T : Y.IdealSheafData) :
    Set.range ⇑(w222195 F T) = (T.support : Set ↥Y) \ (F.support : Set ↥Y) := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    have hp : Scheme.Opens.ι (w913502 F T) p ∈
        ((w913502 F T : (T.subscheme).Opens) : Set ↥(T.subscheme)) := by
      rw [← Scheme.Opens.range_ι]
      exact Set.mem_range_self p
    rw [w328844] at hp
    show T.subschemeι (Scheme.Opens.ι (w913502 F T) p) ∈
        (T.support : Set ↥Y) \ (F.support : Set ↥Y)
    refine ⟨?_, hp⟩
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact Set.mem_range_self _
  · rintro ⟨hy1, hy2⟩
    rw [← Scheme.IdealSheafData.range_subschemeι] at hy1
    obtain ⟨q, rfl⟩ := hy1
    have hq : q ∈ ((w913502 F T : (T.subscheme).Opens) : Set ↥(T.subscheme)) := by
      rw [w328844]
      exact hy2
    rw [← Scheme.Opens.range_ι] at hq
    obtain ⟨p, hp⟩ := hq
    refine ⟨p, ?_⟩
    show T.subschemeι (Scheme.Opens.ι (w913502 F T) p) = T.subschemeι q
    rw [hp]

theorem w098234 {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    [QuasiCompact (w222195 F T)] (V : Y.Opens) :
    QuasiCompact (w222195 (w360251 F V) (w360251 T V)) := by
  constructor
  intro U hU hUc
  have hV := Scheme.Hom.isEmbedding (f := Scheme.Opens.ι V)
  have hg := Scheme.Hom.isEmbedding
    (f := Scheme.Opens.ι (w913502 F T) ≫ T.subschemeι)
  have hg' := Scheme.Hom.isEmbedding
    (f := Scheme.Opens.ι (w913502 (w360251 F V) (w360251 T V)) ≫
      (w360251 T V).subschemeι)
  have w071831 : Set.range ⇑(w222195 (w360251 F V) (w360251 T V))
      = ⇑(Scheme.Opens.ι V) ⁻¹' ((T.support : Set ↥Y) \ (F.support : Set ↥Y)) := by
    rw [w282118, w830706, w830706, Set.preimage_sdiff]
    ext x
    simp only [Set.mem_sdiff, Set.mem_preimage, SetLike.mem_coe,
      Scheme.IdealSheafData.w987728]
  have hUo : IsOpen (⇑(Scheme.Opens.ι V) '' U) := by
    obtain ⟨W, hW, hWU⟩ := hV.toIsInducing.isOpen_iff.mp hU
    rw [← hWU, Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
    exact hW.inter V.isOpen
  have w399732 : IsCompact (⇑(Scheme.Opens.ι V) '' U) := hUc.image hV.continuous
  have w137697 : IsCompact (⇑(w222195 F T) ⁻¹' (⇑(Scheme.Opens.ι V) '' U)) :=
    QuasiCompact.isCompact_preimage _ hUo w399732
  have w102701 : IsCompact (⇑(w222195 F T) ''
      (⇑(w222195 F T) ⁻¹' (⇑(Scheme.Opens.ι V) '' U))) := w137697.image hg.continuous
  rw [Set.image_preimage_eq_inter_range, w282118] at w102701
  have h2 : IsCompact (⇑(Scheme.Opens.ι V) '' (U ∩ ⇑(Scheme.Opens.ι V) ⁻¹'
      ((T.support : Set ↥Y) \ (F.support : Set ↥Y)))) := by
    rw [Set.image_inter_preimage]
    exact w102701
  have h3 := hV.toIsInducing.isCompact_iff.mpr h2
  have w471838 : IsCompact (⇑(w222195 (w360251 F V) (w360251 T V)) ''
      (⇑(w222195 (w360251 F V) (w360251 T V)) ⁻¹' U)) := by
    rw [Set.image_preimage_eq_inter_range, w071831]
    exact h3
  exact hg'.toIsInducing.isCompact_iff.mpr w471838

private theorem w805100 {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    {U : Y.Opens} (hU : IsAffineOpen U) {S : Set ↥Y} (hS : S ⊆ (U : Set ↥Y)) :
    IsCompact S := by
  have : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : NoetherianSpace ↥U := noetherianSpace_of_isAffineOpen U hU
  have h1 : IsCompact ((Subtype.val : ↥U → ↥Y) ⁻¹' S) := NoetherianSpace.isCompact _
  have h2 := h1.image continuous_subtype_val
  have hsub : S ⊆ Set.range (Subtype.val : ↥U → ↥Y) := fun x hx => ⟨⟨x, hS hx⟩, rfl⟩
  rwa [Set.image_preimage_eq_of_subset hsub] at h2

private theorem w953348 {Y : Scheme.{u}}
    [IsLocallyNoetherian Y] (y : ↥Y) :
    ∃ V : Set ↥Y, IsOpen V ∧ y ∈ V ∧ ∀ S ⊆ V, IsCompact S := by
  have h : (⨆ i : Y.affineOpens, (i : Y.Opens)) = ⊤ := iSup_affineOpens_eq_top Y
  have hy : y ∈ (⨆ i : Y.affineOpens, (i : Y.Opens)) := by
    rw [h]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  exact ⟨((i : Y.Opens) : Set ↥Y), (i : Y.Opens).isOpen, hi,
    fun S hS => w805100 i.2 hS⟩

private theorem w963978 {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    {K S : Set ↥Y} (hK : IsCompact K) (hS : S ⊆ K) : IsCompact S := by
  have key : ∀ y : ↥Y, ∃ V : Set ↥Y, IsOpen V ∧ y ∈ V ∧ ∀ S' ⊆ V, IsCompact S' :=
    fun y => w953348 y
  choose V hVopen w552039 hVcomp using key
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V hVopen
    (fun y _ => Set.mem_iUnion.2 ⟨y, w552039 y⟩)
  have w214820 : S = ⋃ y ∈ (t : Set ↥Y), (S ∩ V y) := by
    refine Set.Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht (hS hx))
      exact Set.mem_iUnion₂.2 ⟨y, Finset.mem_coe.2 hy, hx, hxy⟩
    · obtain ⟨y, -, hx1, -⟩ := Set.mem_iUnion₂.1 hx
      exact hx1
  rw [w214820]
  exact t.finite_toSet.isCompact_biUnion fun y _ => hVcomp y _ Set.inter_subset_right

theorem w000701 {Y : Scheme.{u}}
    [IsLocallyNoetherian Y] (F T : Y.IdealSheafData) :
    QuasiCompact (w222195 F T) := by
  constructor
  intro U _ hUc
  have hg := Scheme.Hom.isEmbedding
    (f := Scheme.Opens.ι (w913502 F T) ≫ T.subschemeι)
  have w471838 : IsCompact (⇑(w222195 F T) '' (⇑(w222195 F T) ⁻¹' U)) := by
    rw [Set.image_preimage_eq_inter_range, w282118]
    exact w963978 hUc Set.inter_subset_left
  exact hg.toIsInducing.isCompact_iff.mpr w471838

theorem w211810 {Y : Scheme.{u}}
    [NoetherianSpace Y] (F T : Y.IdealSheafData) :
    QuasiCompact (w222195 F T) := by
  have w246726 := Scheme.Hom.isEmbedding
    (f := Scheme.Opens.ι (w913502 F T) ≫ T.subschemeι)
  have : NoetherianSpace ((w913502 F T).toScheme) :=
    w246726.toIsInducing.noetherianSpace
  exact ⟨fun U _ _ => NoetherianSpace.isCompact _⟩

private theorem w611464 {R : CommRingCat.{u}} (I : Ideal R) :
    Ideal.comap (CommRingCat.Hom.hom (𝟙 R)) I = I := by
  ext x
  simp only [Ideal.mem_comap, CommRingCat.hom_id, RingHom.id_apply]

private theorem w579280 {A : Scheme.{u}} {R : CommRingCat.{u}}
    {P Q : A.Opens} (e : P = Q) (φ : R ⟶ A.presheaf.obj (Opposite.op Q)) :
    RingHom.ker (CommRingCat.Hom.hom (φ ≫ A.presheaf.map (eqToHom e).op))
      = RingHom.ker φ.hom := by
  subst e
  simp

private theorem w719663 {A B : Scheme.{u}} (m : A ⟶ B) [QuasiCompact m]
    (V : B.Opens) : m.ker.comap V.ι = (m ∣_ V).ker := by
  have : QuasiCompact (m ∣_ V) := inferInstance
  apply Scheme.IdealSheafData.ext
  funext U
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Scheme.Hom.ker_apply,
    Scheme.Hom.ker_apply, morphismRestrict_app]
  refine Eq.trans ?_ (w579280 _ _).symm
  simp
  exact w611464 _

private theorem w272932 {A C : Scheme.{u}} {f g : A ⟶ C} (h : f = g)
    (hf : QuasiCompact g) : QuasiCompact f := by
  subst h
  exact hf

private theorem w291147 {A B C : Scheme.{u}} (a : A ⟶ B) (m : B ⟶ C)
    [QuasiCompact m] [QuasiCompact (a ≫ m)] : m.ker ≤ (a ≫ m).ker := by
  rw [Scheme.IdealSheafData.le_def]
  intro U
  rw [Scheme.Hom.ker_apply, Scheme.Hom.ker_apply]
  intro x hx
  rw [RingHom.mem_ker] at hx
  have key : ((a ≫ m).app U.1).hom x = (a.app (m ⁻¹ᵁ U.1)).hom ((m.app U.1).hom x) :=
    congrArg (fun φ => (CommRingCat.Hom.hom φ) x) (Scheme.Hom.comp_app a m U.1)
  refine RingHom.mem_ker.mpr ?_
  rw [key, hx]
  exact map_zero _

private theorem w725541 {A B C : Scheme.{u}} (u : A ⟶ C) (v : B ⟶ C)
    (hu : QuasiCompact u) (w573381 : QuasiCompact v) (a : A ⟶ B) (b : B ⟶ A)
    (ha : a ≫ v = u) (hb : b ≫ u = v) : u.ker = v.ker := by
  have := hu
  have := w573381
  have h1 : QuasiCompact (a ≫ v) := w272932 ha hu
  have h2 : QuasiCompact (b ≫ u) := w272932 hb w573381
  refine le_antisymm ?_ ?_
  · rw [← hb]
    exact w291147 b u
  · rw [← ha]
    exact w291147 a v

private theorem w010059 {A B : Scheme.{u}} {φ ψ : A ⟶ B} (h : φ = ψ) (x : ↥A) :
    φ x = ψ x := by rw [h]

private theorem w137230 {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    (z : ↥(T.subscheme)) :
    z ∈ ((w913502 F T : (T.subscheme).Opens) : Set ↥(T.subscheme))
      ↔ T.subschemeι z ∉ ((F.support : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  rw [w328844]
  exact Iff.rfl

private theorem w795063 {Y : Scheme.{u}} (T : Y.IdealSheafData)
    (V : Y.Opens) :
    (∃ p : ((T.comap V.ι).subscheme) ⟶ (T.subschemeι ⁻¹ᵁ V).toScheme,
        p ≫ (T.subschemeι ∣_ V) = (T.comap V.ι).subschemeι) ∧
      (∃ q : (T.subschemeι ⁻¹ᵁ V).toScheme ⟶ ((T.comap V.ι).subscheme),
        q ≫ (T.comap V.ι).subschemeι = T.subschemeι ∣_ V) := by
  have : IsClosedImmersion (T.subschemeι ∣_ V) := inferInstance
  have w441061 : (T.subschemeι ∣_ V).ker = ((T.comap V.ι).subschemeι).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, ← w719663,
      Scheme.IdealSheafData.ker_subschemeι]
  refine ⟨⟨IsClosedImmersion.lift (T.subschemeι ∣_ V) ((T.comap V.ι).subschemeι) w441061.le,
      by simp⟩,
    ⟨IsClosedImmersion.lift ((T.comap V.ι).subschemeι) (T.subschemeι ∣_ V) w441061.ge, by simp⟩⟩

private theorem w349094 {Y : Scheme.{u}}
    (F T : Y.IdealSheafData) (V : Y.Opens) :
    ∃ a : (w913502 (F.comap V.ι) (T.comap V.ι)).toScheme ⟶
        (w222195 F T ⁻¹ᵁ V).toScheme,
      a ≫ (w222195 F T ∣_ V) = w222195 (F.comap V.ι) (T.comap V.ι) := by
  obtain ⟨⟨p, hp⟩, -⟩ := w795063 T V
  have w958299 : (Scheme.Opens.ι (w913502 (F.comap V.ι) (T.comap V.ι)) ≫ p ≫
        Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V)) ≫ T.subschemeι
      = w222195 (F.comap V.ι) (T.comap V.ι) ≫ V.ι := by
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι T.subschemeι V,
      ← Category.assoc p, hp, w348406 (F.comap V.ι) (T.comap V.ι), Category.assoc]
  have w937888 : Set.range ⇑(Scheme.Opens.ι (w913502 (F.comap V.ι) (T.comap V.ι)) ≫ p ≫
        Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V))
      ⊆ Set.range ⇑(Scheme.Opens.ι (w913502 F T)) := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι, w137230]
    have hx : Scheme.Opens.ι (w913502 (F.comap V.ι) (T.comap V.ι)) x
        ∈ ((w913502 (F.comap V.ι) (T.comap V.ι) :
            ((T.comap V.ι).subscheme).Opens) : Set ↥((T.comap V.ι).subscheme)) := by
      rw [← Scheme.Opens.range_ι]
      exact Set.mem_range_self _
    have key : T.subschemeι
          ((Scheme.Opens.ι (w913502 (F.comap V.ι) (T.comap V.ι)) ≫ p ≫
            Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V)) x)
        = V.ι (w222195 (F.comap V.ι) (T.comap V.ι) x) := w010059 w958299 x
    rw [key]
    intro hcon
    refine (w137230 (F.comap V.ι) (T.comap V.ι) _).mp hx ?_
    rw [SetLike.mem_coe, Scheme.IdealSheafData.w987728]
    exact SetLike.mem_coe.mp hcon
  obtain ⟨c, hc⟩ : ∃ c : (w913502 (F.comap V.ι) (T.comap V.ι)).toScheme ⟶
      (w913502 F T).toScheme,
      c ≫ Scheme.Opens.ι (w913502 F T)
        = Scheme.Opens.ι (w913502 (F.comap V.ι) (T.comap V.ι)) ≫ p ≫
            Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V) :=
    ⟨IsOpenImmersion.lift (Scheme.Opens.ι (w913502 F T))
      (Scheme.Opens.ι (w913502 (F.comap V.ι) (T.comap V.ι)) ≫ p ≫
        Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V)) w937888, by simp⟩
  have hc' : c ≫ w222195 F T
      = w222195 (F.comap V.ι) (T.comap V.ι) ≫ V.ι := by
    have h0 : (c ≫ Scheme.Opens.ι (w913502 F T)) ≫ T.subschemeι
        = w222195 (F.comap V.ι) (T.comap V.ι) ≫ V.ι := by
      rw [hc]
      exact w958299
    rw [w348406 F T, ← Category.assoc]
    exact h0
  have w261806 : Set.range ⇑c
      ⊆ Set.range ⇑(Scheme.Opens.ι (w222195 F T ⁻¹ᵁ V)) := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    show w222195 F T (c x) ∈ ((V : Y.Opens) : Set ↥Y)
    have key : w222195 F T (c x)
        = V.ι (w222195 (F.comap V.ι) (T.comap V.ι) x) := w010059 hc' x
    rw [key, ← Scheme.Opens.range_ι]
    exact Set.mem_range_self _
  obtain ⟨a, ha⟩ : ∃ a : (w913502 (F.comap V.ι) (T.comap V.ι)).toScheme ⟶
      (w222195 F T ⁻¹ᵁ V).toScheme,
      a ≫ Scheme.Opens.ι (w222195 F T ⁻¹ᵁ V) = c :=
    ⟨IsOpenImmersion.lift (Scheme.Opens.ι (w222195 F T ⁻¹ᵁ V)) c w261806, by simp⟩
  refine ⟨a, ?_⟩
  rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, ha]
  exact hc'

private theorem w622966 {Y : Scheme.{u}}
    (F T : Y.IdealSheafData) (V : Y.Opens) :
    ∃ b : (w222195 F T ⁻¹ᵁ V).toScheme ⟶
        (w913502 (F.comap V.ι) (T.comap V.ι)).toScheme,
      b ≫ w222195 (F.comap V.ι) (T.comap V.ι) = w222195 F T ∣_ V := by
  obtain ⟨-, ⟨q, hq⟩⟩ := w795063 T V
  have w350599 : Set.range ⇑(Scheme.Opens.ι (w222195 F T ⁻¹ᵁ V) ≫
        Scheme.Opens.ι (w913502 F T))
      ⊆ Set.range ⇑(Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V)) := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hy : Scheme.Opens.ι (w222195 F T ⁻¹ᵁ V) y
        ∈ ((w222195 F T ⁻¹ᵁ V : ((w913502 F T).toScheme).Opens) :
            Set ↥((w913502 F T).toScheme)) := by
      rw [← Scheme.Opens.range_ι]
      exact Set.mem_range_self _
    exact hy
  obtain ⟨w, hw⟩ : ∃ w : (w222195 F T ⁻¹ᵁ V).toScheme ⟶
      (T.subschemeι ⁻¹ᵁ V).toScheme,
      w ≫ Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V)
        = Scheme.Opens.ι (w222195 F T ⁻¹ᵁ V) ≫
            Scheme.Opens.ι (w913502 F T) :=
    ⟨IsOpenImmersion.lift (Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V))
      (Scheme.Opens.ι (w222195 F T ⁻¹ᵁ V) ≫
        Scheme.Opens.ι (w913502 F T)) w350599, by simp⟩
  have w184878 : Set.range ⇑(w ≫ q)
      ⊆ Set.range ⇑(Scheme.Opens.ι (w913502 (F.comap V.ι) (T.comap V.ι))) := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι, w137230, SetLike.mem_coe,
      Scheme.IdealSheafData.w987728]
    have hy : Scheme.Opens.ι (w913502 F T)
          (Scheme.Opens.ι (w222195 F T ⁻¹ᵁ V) y)
        ∈ ((w913502 F T : (T.subscheme).Opens) : Set ↥(T.subscheme)) := by
      rw [← Scheme.Opens.range_ι]
      exact Set.mem_range_self _
    have key : V.ι ((T.comap V.ι).subschemeι ((w ≫ q) y))
        = T.subschemeι (Scheme.Opens.ι (w913502 F T)
            (Scheme.Opens.ι (w222195 F T ⁻¹ᵁ V) y)) := by
      have e1 : (T.comap V.ι).subschemeι ((w ≫ q) y) = (T.subschemeι ∣_ V) (w y) :=
        w010059 hq (w y)
      have e2 : V.ι ((T.subschemeι ∣_ V) (w y))
          = T.subschemeι (Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V) (w y)) :=
        w010059 (morphismRestrict_ι T.subschemeι V) (w y)
      have w694113 : Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V) (w y)
          = Scheme.Opens.ι (w913502 F T)
              (Scheme.Opens.ι (w222195 F T ⁻¹ᵁ V) y) :=
        w010059 hw y
      rw [e1, e2, w694113]
    rw [key]
    exact (w137230 F T _).mp hy
  obtain ⟨b, w055743⟩ : ∃ b : (w222195 F T ⁻¹ᵁ V).toScheme ⟶
      (w913502 (F.comap V.ι) (T.comap V.ι)).toScheme,
      b ≫ Scheme.Opens.ι (w913502 (F.comap V.ι) (T.comap V.ι)) = w ≫ q :=
    ⟨IsOpenImmersion.lift (Scheme.Opens.ι (w913502 (F.comap V.ι) (T.comap V.ι)))
      (w ≫ q) w184878, by simp⟩
  have hb' : (w ≫ q) ≫ ((T.comap V.ι).subschemeι ≫ V.ι)
      = Scheme.Opens.ι (w222195 F T ⁻¹ᵁ V) ≫
          (Scheme.Opens.ι (w913502 F T) ≫ T.subschemeι) := by
    rw [Category.assoc, ← Category.assoc q, hq, morphismRestrict_ι, ← Category.assoc w, hw,
      Category.assoc]
  refine ⟨b, ?_⟩
  rw [← cancel_mono V.ι, w348406 (F.comap V.ι) (T.comap V.ι),
    ← Category.assoc b, w055743, Category.assoc, morphismRestrict_ι]
  exact hb'

theorem w382699 {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    [QuasiCompact (w222195 F T)] (V : Y.Opens) :
    w360251 (v243604 F T) V = v243604 (w360251 F V) (w360251 T V) := by
  have w731447 := w098234 F T V
  rw [w830706, w225157, w719663, w225157]
  obtain ⟨a, ha⟩ := w349094 F T V
  obtain ⟨b, hb⟩ := w622966 F T V
  exact w725541 _ _ inferInstance w731447 b a hb ha

private theorem w721720 {Y : Scheme.{u}} (V : Y.affineOpens)
    (t : Γ(Y, V.1)) {x : ↥Y} (hx : x ∈ V.1) :
    x ∈ Y.basicOpen t ↔ t ∉ (V.2.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have h1 : V.2.fromSpec.base (V.2.primeIdealOf ⟨x, hx⟩) = x := V.2.fromSpec_primeIdealOf ⟨x, hx⟩
  have h2 : (V.2.primeIdealOf ⟨x, hx⟩) ∈ V.2.fromSpec ⁻¹ᵁ Y.basicOpen t ↔ x ∈ Y.basicOpen t := by
    constructor
    · intro h
      rw [← h1]
      exact h
    · intro h
      show V.2.fromSpec.base (V.2.primeIdealOf ⟨x, hx⟩) ∈ Y.basicOpen t
      rw [h1]
      exact h
  rw [← h2, V.2.fromSpec_preimage_basicOpen]
  exact PrimeSpectrum.mem_basicOpen t _

private theorem w442138 {Y : Scheme.{u}} (F : Y.IdealSheafData)
    (V : Y.affineOpens) (t : Γ(Y, V.1)) (ht : F.ideal V = Ideal.span {t}) :
    F.support.compl ⊓ V.1 = Y.basicOpen t := by
  have key : ∀ (x : ↥Y), x ∈ V.1 → (x ∈ F.support ↔ x ∉ Y.basicOpen t) := by
    intro x hx
    rw [F.mem_support_iff_of_mem hx, ht, Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff]
    simp only [Set.mem_singleton_iff, forall_eq]
  refine le_antisymm (fun x hx => ?_) (le_inf (fun x hx => ?_) (Y.basicOpen_le t))
  · have hx1 : x ∈ F.support.compl := hx.1
    have hx2 : x ∈ V.1 := hx.2
    by_contra hb
    exact hx1 ((key x hx2).mpr hb)
  · exact fun hs => ((key x (Y.basicOpen_le t hx)).mp hs) hx

private theorem w491566 {S : Scheme.{u}} (W V' : S.Opens) :
    Scheme.Opens.ι W ''ᵁ (Scheme.Opens.ι W ⁻¹ᵁ V') ≤ V' := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact inf_le_right

private theorem w328392 {S : Scheme.{u}} {A B P : S.Opens} (e : A = B) (hA : A ≤ P)
    (hB : B ≤ P) (z : Γ(S, P)) :
    ((S.presheaf.map (homOfLE hA).op).hom z = 0) ↔
      ((S.presheaf.map (homOfLE hB).op).hom z = 0) := by
  subst e
  rfl

private theorem w743175 {S : Scheme.{u}} {P : S.Opens} (hP : IsAffineOpen P)
    (s y : Γ(S, P)) :
    (S.presheaf.map (homOfLE (S.basicOpen_le s)).op).hom y = 0 ↔ ∃ n : ℕ, s ^ n * y = 0 := by
  have := hP.isLocalization_basicOpen s
  have halg : ∀ z : Γ(S, P), algebraMap Γ(S, P) Γ(S, S.basicOpen s) z
      = (S.presheaf.map (homOfLE (S.basicOpen_le s)).op).hom z := fun _ => rfl
  rw [← halg y]
  constructor
  · intro hy
    have h0 : algebraMap Γ(S, P) Γ(S, S.basicOpen s) y
        = algebraMap Γ(S, P) Γ(S, S.basicOpen s) 0 := by
      rw [map_zero]
      exact hy
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers s)
      Γ(S, S.basicOpen s)).mp h0
    obtain ⟨n, hn⟩ := c.2
    refine ⟨n, ?_⟩
    rw [mul_zero] at hc
    rw [← hn] at hc
    exact hc
  · rintro ⟨n, hn⟩
    have hu : IsUnit (algebraMap Γ(S, P) Γ(S, S.basicOpen s) s) :=
      IsLocalization.map_units (M := Submonoid.powers s) Γ(S, S.basicOpen s)
        ⟨s, Submonoid.mem_powers s⟩
    have h2 := congrArg (algebraMap Γ(S, P) Γ(S, S.basicOpen s)) hn
    rw [map_mul, map_pow, map_zero] at h2
    obtain ⟨v, w573381⟩ := hu.pow n
    have h4 : (v : Γ(S, S.basicOpen s)) * algebraMap Γ(S, P) Γ(S, S.basicOpen s) y = 0 := by
      rw [w573381]
      exact h2
    have h5 := congrArg
      (fun z => ((v⁻¹ : (Γ(S, S.basicOpen s))ˣ) : Γ(S, S.basicOpen s)) * z) h4
    simpa using h5

private theorem w760840 {Y : Scheme.{u}} (T : Y.IdealSheafData) (U : Y.affineOpens) :
    RingHom.ker ((T.subschemeι.app U.1)).hom = T.ideal U := by
  have : QuasiCompact T.subschemeι := inferInstance
  rw [← Scheme.Hom.ker_apply, Scheme.IdealSheafData.ker_subschemeι]

theorem w535150 {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    [QuasiCompact (w222195 F T)] (V : Y.affineOpens) (t : Γ(Y, V.1))
    (ht : F.ideal V = Ideal.span {t}) (f : Γ(Y, V.1)) :
    f ∈ (v243604 F T).ideal V ↔ ∃ n : ℕ, t ^ n * f ∈ T.ideal V := by
  have w992554 : IsAffineOpen (T.subschemeι ⁻¹ᵁ V.1) := V.2.preimage T.subschemeι
  have w572827 : Scheme.Opens.ι (w913502 F T) ''ᵁ
        (Scheme.Opens.ι (w913502 F T) ⁻¹ᵁ (T.subschemeι ⁻¹ᵁ V.1)) =
      T.subscheme.basicOpen ((T.subschemeι.app V.1).hom t) := by
    have h1 : (T.subschemeι ⁻¹ᵁ F.support.compl) ⊓ (T.subschemeι ⁻¹ᵁ V.1)
        = T.subschemeι ⁻¹ᵁ (F.support.compl ⊓ V.1) := rfl
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    show (T.subschemeι ⁻¹ᵁ F.support.compl) ⊓ (T.subschemeι ⁻¹ᵁ V.1) = _
    rw [h1, w442138 F V t ht, Scheme.preimage_basicOpen]
  have w963259 : ∀ z : Γ(T.subscheme, T.subschemeι ⁻¹ᵁ V.1),
      ((Scheme.Opens.ι (w913502 F T)).app (T.subschemeι ⁻¹ᵁ V.1)).hom z = 0 ↔
      (T.subscheme.presheaf.map (homOfLE
        (T.subscheme.basicOpen_le ((T.subschemeι.app V.1).hom t))).op).hom z = 0 := by
    intro z
    have e1 : ((Scheme.Opens.ι (w913502 F T)).app (T.subschemeι ⁻¹ᵁ V.1)).hom z
        = (T.subscheme.presheaf.map (homOfLE
            (w491566 (w913502 F T) (T.subschemeι ⁻¹ᵁ V.1))).op).hom z := rfl
    rw [e1]
    exact w328392 w572827 _ _ z
  have hS : f ∈ (v243604 F T).ideal V ↔ ((w222195 F T).app V.1).hom f = 0 := by
    rw [w225157, Scheme.Hom.ker_apply]
    exact RingHom.mem_ker
  have hT : ∀ a : Γ(Y, V.1), a ∈ T.ideal V ↔ (T.subschemeι.app V.1).hom a = 0 := by
    intro a
    rw [← w760840 T V]
    exact RingHom.mem_ker
  have hmul : ∀ (n : ℕ) (a : Γ(Y, V.1)),
      (T.subschemeι.app V.1).hom (t ^ n * a)
        = ((T.subschemeι.app V.1).hom t) ^ n * ((T.subschemeι.app V.1).hom a) := by
    intro n a
    rw [map_mul, map_pow]
  have main : ((Scheme.Opens.ι (w913502 F T)).app (T.subschemeι ⁻¹ᵁ V.1)).hom
      ((T.subschemeι.app V.1).hom f) = 0 ↔ ∃ n : ℕ, t ^ n * f ∈ T.ideal V := by
    rw [w963259 ((T.subschemeι.app V.1).hom f),
      w743175 w992554 ((T.subschemeι.app V.1).hom t)
        ((T.subschemeι.app V.1).hom f)]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, (hT _).mpr ?_⟩
      rw [hmul]
      exact hn
    · rintro ⟨n, hn⟩
      have h := (hT _).mp hn
      rw [hmul] at h
      exact ⟨n, h⟩
  exact hS.trans main

theorem w158619 {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    [QuasiCompact (w222195 F T)] (V : Y.affineOpens) (t : Γ(Y, V.1))
    (ht : F.ideal V = Ideal.span {t}) (J : Ideal Γ(Y, V.1))
    (w697923 : T.ideal V = Ideal.span {t} * J)
    (w513829 : ∀ g : Γ(Y, V.1), t * g ∈ J → g ∈ J) :
    (v243604 F T).ideal V = J := by
  have hsub : Ideal.span {t} * J ≤ J :=
    Ideal.mul_le.2 (fun r _ s hs => J.mul_mem_left r hs)
  have w127870 : ∀ (n : ℕ) (g : Γ(Y, V.1)), t ^ n * g ∈ J → g ∈ J := by
    intro n
    induction n with
    | zero =>
        intro g hg
        simpa using hg
    | succ m ih =>
        intro g hg
        refine w513829 g (ih (t * g) ?_)
        have hrw : t ^ m * (t * g) = t ^ (m + 1) * g := by ring
        rw [hrw]
        exact hg
  ext f
  rw [w535150 F T V t ht f]
  constructor
  · rintro ⟨n, hn⟩
    rw [w697923] at hn
    exact w127870 n f (hsub hn)
  · intro hf
    refine ⟨1, ?_⟩
    rw [w697923, pow_one]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self t) hf

theorem w020643 {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    [QuasiCompact (w222195 F T)] (V : Y.affineOpens) (t : Γ(Y, V.1))
    (ht : F.ideal V = Ideal.span {t}) (m : ℕ)
    (hm : Ideal.span {t ^ m} ≤ T.ideal V) :
    (v243604 F T).ideal V = ⊤ := by
  have htm : t ^ m ∈ T.ideal V := hm (Ideal.mem_span_singleton_self _)
  rw [Ideal.eq_top_iff_one, w535150 F T V t ht 1]
  exact ⟨m, by simpa using htm⟩

theorem w785809 {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    [QuasiCompact (w222195 F T)] (V : Y.affineOpens) (t : Γ(Y, V.1))
    (ht : F.ideal V = Ideal.span {t}) (hu : IsUnit t) :
    (v243604 F T).ideal V = T.ideal V := by
  ext f
  rw [w535150 F T V t ht f]
  constructor
  · rintro ⟨n, hn⟩
    exact ((T.ideal V).unit_mul_mem_iff_mem (hu.pow n)).mp hn
  · intro hf
    exact ⟨0, by simpa using hf⟩

theorem w202412 {X X' X₁ : Scheme.{u}} (π : X₁ ⟶ X) (π' : X₁ ⟶ X')
    (Z D : X.IdealSheafData) (Z' D' : X'.IdealSheafData)
    (w512847 : Z.comap π = Z'.comap π') (hD : D.comap π = D'.comap π') :
    w138317 π Z D = w138317 π' Z' D' := by
  rw [w024923 π Z D, w024923 π' Z' D', w512847, hD]

theorem w189604 {X V' : Scheme.{u}} (U : X.Opens) (g : V' ⟶ U.toScheme)
    (Z D : X.IdealSheafData) :
    w138317 (g ≫ U.ι) Z D = w138317 g (w360251 Z U) (w360251 D U) := by
  refine w202412 (g ≫ U.ι) g Z D (w360251 Z U)
    (w360251 D U) ?_ ?_
  · simp [w830706, Scheme.IdealSheafData.comap_comp]
  · simp [w830706, Scheme.IdealSheafData.comap_comp]

theorem w446271 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z D : X.IdealSheafData)
    [QuasiCompact (w547425 π Z D)] (V : X₁.Opens) :
    w360251 (w138317 π Z D) V = w138317 (V.ι ≫ π) Z D := by
  have hqc : QuasiCompact (w222195 (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (w547425 π Z D))
  rw [w024923 π Z D, w024923 (V.ι ≫ π) Z D,
    w382699 (Z.comap π) (D.comap π) V, w830706, w830706,
    Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]

private theorem w901866 {Y : Scheme.{u}}
    {F F' T T' : Y.IdealSheafData} (hF : F = F') (hT : T = T')
    (h : QuasiCompact (w222195 F T)) :
    QuasiCompact (w222195 F' T') := by
  subst hF
  subst hT
  exact h

theorem w420422 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (w547425 π Z D)] (V : X₁.Opens) :
    QuasiCompact (w547425 (V.ι ≫ π) Z D) := by
  have hqc : QuasiCompact (w222195 (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (w547425 π Z D))
  have h2 : QuasiCompact (w222195 (w360251 (Z.comap π) V)
      (w360251 (D.comap π) V)) :=
    w098234 (Z.comap π) (D.comap π) V
  have w512847 : w360251 (Z.comap π) V = Z.comap (V.ι ≫ π) := by
    rw [w830706, Scheme.IdealSheafData.comap_comp]
  have hD : w360251 (D.comap π) V = D.comap (V.ι ≫ π) := by
    rw [w830706, Scheme.IdealSheafData.comap_comp]
  show QuasiCompact (w222195 (Z.comap (V.ι ≫ π)) (D.comap (V.ι ≫ π)))
  exact w901866 w512847 hD h2

theorem w909319 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z D : X.IdealSheafData)
    [QuasiCompact (w547425 π Z D)] (V : X₁.affineOpens) (t : Γ(X₁, V.1))
    (ht : (Z.comap π).ideal V = Ideal.span {t}) (f : Γ(X₁, V.1)) :
    f ∈ (w138317 π Z D).ideal V ↔ ∃ n : ℕ, t ^ n * f ∈ (D.comap π).ideal V := by
  have hqc : QuasiCompact (w222195 (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (w547425 π Z D))
  rw [w024923 π Z D]
  exact w535150 (Z.comap π) (D.comap π) V t ht f

theorem w585140 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (w547425 π Z D)]
    (V : X₁.affineOpens) (t : Γ(X₁, V.1))
    (ht : (Z.comap π).ideal V = Ideal.span {t}) (hu : IsUnit t) :
    (w138317 π Z D).ideal V = (D.comap π).ideal V := by
  have hqc : QuasiCompact (w222195 (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (w547425 π Z D))
  rw [w024923 π Z D]
  exact w785809 (Z.comap π) (D.comap π) V t ht hu

theorem w689813 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (w547425 π Z D)]
    (V : X₁.affineOpens) (t : Γ(X₁, V.1))
    (ht : (Z.comap π).ideal V = Ideal.span {t}) (J : Ideal Γ(X₁, V.1))
    (w673276 : (D.comap π).ideal V = Ideal.span {t} * J)
    (w513829 : ∀ g : Γ(X₁, V.1), t * g ∈ J → g ∈ J) :
    (w138317 π Z D).ideal V = J := by
  have hqc : QuasiCompact (w222195 (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (w547425 π Z D))
  rw [w024923 π Z D]
  exact w158619 (Z.comap π) (D.comap π) V t ht J w673276 w513829

theorem w344079 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (w547425 π Z D)]
    (V : X₁.affineOpens) (t : Γ(X₁, V.1))
    (ht : (Z.comap π).ideal V = Ideal.span {t}) (m : ℕ)
    (hm : Ideal.span {t ^ m} ≤ (D.comap π).ideal V) :
    (w138317 π Z D).ideal V = ⊤ := by
  have hqc : QuasiCompact (w222195 (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (w547425 π Z D))
  rw [w024923 π Z D]
  exact w020643 (Z.comap π) (D.comap π) V t ht m hm

theorem w167390 {X X₁ : Scheme.{u}}
    [NoetherianSpace X₁] (π : X₁ ⟶ X) (Z D : X.IdealSheafData) :
    QuasiCompact (w547425 π Z D) := by
  show QuasiCompact (w222195 (Z.comap π) (D.comap π))
  exact w211810 (Z.comap π) (D.comap π)

end w947660
