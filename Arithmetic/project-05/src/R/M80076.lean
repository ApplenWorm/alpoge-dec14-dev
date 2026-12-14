import Mathlib
import R.M92452
import R.M09175
import R.M27521
import R.M25534
import R.M98547
import R.M43716
import R.M66304
import R.M88821
import R.M06676
import R.M83389
import R.M83962
import R.M01475
import R.M31313
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

private theorem w908836 {A B : Scheme.{u}} (f : A ⟶ B)
    [AlgebraicGeometry.IsClosedImmersion f]
    (h : TopologicalSpace.NoetherianSpace ↥B) : TopologicalSpace.NoetherianSpace ↥A := by
  have := h
  exact (Scheme.Hom.isClosedEmbedding f).toIsEmbedding.toIsInducing.noetherianSpace

private theorem w058470 {A B : Scheme.{u}} (f : A ⟶ B)
    [AlgebraicGeometry.IsOpenImmersion f]
    (h : TopologicalSpace.NoetherianSpace ↥B) : TopologicalSpace.NoetherianSpace ↥A := by
  have := h
  exact f.isOpenEmbedding.toIsEmbedding.toIsInducing.noetherianSpace

private theorem w680935 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    Set.range ⇑(f ≫ g).base = ⇑g.base '' Set.range ⇑f.base := by
  ext x
  simp [Set.range_comp]

private theorem w167390 {X X₁ : Scheme.{u}}
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (h : TopologicalSpace.NoetherianSpace ↥X₁) :
    AlgebraicGeometry.QuasiCompact (w547425 π Z D) := by
  have := w058470 (Scheme.Opens.ι (w745854 π Z D))
    (w908836 (D.comap π).subschemeι h)
  infer_instance

private theorem w080694 {A B T : Scheme.{u}} (f : A ⟶ T) (g : B ⟶ T)
    (e : A ≅ B) (h : e.hom ≫ g = f) : Scheme.Hom.ker f = Scheme.Hom.ker g := by
  have : CategoryTheory.IsIso e.hom := ⟨⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩
  exact w680901 f g e.hom h

private theorem w307937 {A X : Scheme.{u}} (a : A ⟶ X)
    (U : X.Opens) (V : A.Opens)
    (hle : ((a ⁻¹ᵁ U : A.Opens) : Set ↥A) ⊆ ((V : A.Opens) : Set ↥A))
    [AlgebraicGeometry.QuasiCompact a]
    [AlgebraicGeometry.QuasiCompact (Scheme.Opens.ι V ≫ a)] :
    (Scheme.Hom.ker (Scheme.Opens.ι V ≫ a)).comap (Scheme.Opens.ι U)
      = (Scheme.Hom.ker a).comap (Scheme.Opens.ι U) := by
  have w186623 : ((Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U) : (V.toScheme).Opens) :
        Set ↥(V.toScheme))
      = ⇑(Scheme.Opens.ι V).base ⁻¹' ((a ⁻¹ᵁ U : A.Opens) : Set ↥A) := rfl
  have w840460 : Set.range ⇑(Scheme.Opens.ι V).base = ((V : A.Opens) : Set ↥A) :=
    Scheme.Opens.range_ι V
  have hrange : Set.range
        ⇑(Scheme.Opens.ι (Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U)) ≫ Scheme.Opens.ι V).base
      = Set.range ⇑(Scheme.Opens.ι (a ⁻¹ᵁ U)).base := by
    rw [w680935, Scheme.Opens.range_ι, Scheme.Opens.range_ι, w186623,
      Set.image_preimage_eq_inter_range, w840460, Set.inter_eq_self_of_subset_left hle]
  have hfac := IsOpenImmersion.isoOfRangeEq_hom_fac
      (Scheme.Opens.ι (Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U)) ≫ Scheme.Opens.ι V)
      (Scheme.Opens.ι (a ⁻¹ᵁ U)) hrange
  have h1 : ((Scheme.Opens.ι V ≫ a) ∣_ U) ≫ Scheme.Opens.ι U
      = Scheme.Opens.ι (Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U)) ≫ (Scheme.Opens.ι V ≫ a) :=
    morphismRestrict_ι (Scheme.Opens.ι V ≫ a) U
  have hcomm : (IsOpenImmersion.isoOfRangeEq
        (Scheme.Opens.ι (Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U)) ≫ Scheme.Opens.ι V)
        (Scheme.Opens.ι (a ⁻¹ᵁ U)) hrange).hom ≫ (a ∣_ U)
      = (Scheme.Opens.ι V ≫ a) ∣_ U := by
    refine (cancel_mono (Scheme.Opens.ι U)).mp ?_
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hfac]
    exact (Category.assoc _ _ _).trans h1.symm
  rw [w639062 (Scheme.Opens.ι V ≫ a) U,
    w639062 a U]
  exact w080694 _ _ _ hcomm

private theorem w055752 {X : Scheme.{u}} {J J' : X.IdealSheafData} (h : J = J')
    {T : Scheme.{u}} (f : T ⟶ X)
    (he : ∃ e : J'.subscheme ≅ T, e.hom ≫ f = J'.subschemeι) :
    ∃ e : J.subscheme ≅ T, e.hom ≫ f = J.subschemeι := by
  subst h
  exact he

private theorem w418061 {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] (f : A → B) (hf : Topology.IsOpenEmbedding f)
    (w005232 : IsClosed (Set.range f)) {T : Set A} (hT : T ∈ irreducibleComponents A) :
    f '' T ∈ irreducibleComponents B := by
  have w081320 : IsIrreducible T := hT.1
  have hmax : ∀ ⦃D : Set B⦄, IsIrreducible D → f '' T ≤ D → D ≤ f '' T := by
    intro D hD w294994
    have w378662 : D ⊆ Set.range f := by
      by_contra hcon
      obtain ⟨z, w201816, hz⟩ := Set.not_subset.mp hcon
      obtain ⟨a0, ha0⟩ := w081320.1
      have hw : (D ∩ Set.range f).Nonempty := ⟨f a0, w294994 ⟨a0, ha0, rfl⟩, ⟨a0, rfl⟩⟩
      obtain ⟨y, -, hy1, hy2⟩ :=
        hD.2 (Set.range f) (Set.range f)ᶜ hf.isOpen_range w005232.isOpen_compl hw ⟨z, w201816, hz⟩
      exact hy2 hy1
    have hpre : IsIrreducible (f ⁻¹' D) := by
      constructor
      · obtain ⟨b, hb⟩ := hD.1
        obtain ⟨a, rfl⟩ := w378662 hb
        exact ⟨a, hb⟩
      · intro O₁ O₂ w465270 w502098 h₁ h₂
        obtain ⟨x₁, w789495, w617359⟩ := h₁
        obtain ⟨x₂, w516265, w668671⟩ := h₂
        obtain ⟨y, w492350, hy1, hy2⟩ :=
          hD.2 (f '' O₁) (f '' O₂) (hf.isOpenMap _ w465270) (hf.isOpenMap _ w502098)
            ⟨f x₁, w789495, ⟨x₁, w617359, rfl⟩⟩ ⟨f x₂, w516265, ⟨x₂, w668671, rfl⟩⟩
        obtain ⟨a₁, ha₁, w004200⟩ := hy1
        obtain ⟨a₂, ha₂, w831532⟩ := hy2
        refine ⟨a₂, ?_, ?_, ha₂⟩
        · show f a₂ ∈ D
          rw [w831532]
          exact w492350
        · have w214820 : a₂ = a₁ := hf.injective (w831532.trans w004200.symm)
          rw [w214820]
          exact ha₁
    have w438916 : T ≤ f ⁻¹' D := fun x hx => w294994 ⟨x, hx, rfl⟩
    intro y hy
    obtain ⟨a, rfl⟩ := w378662 hy
    exact ⟨a, hT.2 hpre w438916 hy, rfl⟩
  exact ⟨w081320.image f hf.continuous.continuousOn, hmax⟩

private def w898238 (A F G : Scheme.{u}) : (A ⨿ (F ⨿ G)) ⟶ ((A ⨿ G) ⨿ F) :=
  coprod.desc (coprod.inl ≫ coprod.inl) (coprod.desc coprod.inr (coprod.inr ≫ coprod.inl))

private def w089751 (A F G : Scheme.{u}) : ((A ⨿ G) ⨿ F) ⟶ (A ⨿ (F ⨿ G)) :=
  coprod.desc (coprod.desc coprod.inl (coprod.inr ≫ coprod.inr)) (coprod.inl ≫ coprod.inr)

private theorem w235866 (A F G : Scheme.{u}) :
    CategoryTheory.IsIso (w898238 A F G) := by
  refine ⟨⟨w089751 A F G, ?_, ?_⟩⟩
  · refine coprod.hom_ext ?_ (coprod.hom_ext ?_ ?_) <;>
      simp only [w898238, w089751, Category.assoc, coprod.inl_desc,
        coprod.inr_desc, coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.comp_id]
  · refine coprod.hom_ext (coprod.hom_ext ?_ ?_) ?_ <;>
      simp only [w898238, w089751, Category.assoc, coprod.inl_desc,
        coprod.inr_desc, coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.comp_id]

private theorem w357554 {A B F G : Scheme.{u}} (a : A ⟶ B) (g : G ⟶ B)
    (K : B.IdealSheafData) (J : (B ⨿ F).IdealSheafData)
    (hinl : J.comap (coprod.inl : B ⟶ B ⨿ F) = K)
    (hinr : J.comap (coprod.inr : F ⟶ B ⨿ F) = ⊤)
    (h : w718279 (coprod.desc a g) K) :
    w718279 (coprod.desc (a ≫ (coprod.inl : B ⟶ B ⨿ F))
      (coprod.desc (coprod.inr : F ⟶ B ⨿ F) (g ≫ (coprod.inl : B ⟶ B ⨿ F)))) J := by
  have w428092 : w718279 (coprod.map (coprod.desc a g) (𝟙 F)) J := by
    refine w718279.v058092 ?_ ?_
    · rw [hinl]
      exact h
    · rw [hinr]
      exact w897332 _
  have := w235866 A F G
  have hfac : w898238 A F G ≫ coprod.map (coprod.desc a g) (𝟙 F)
      = coprod.desc (a ≫ (coprod.inl : B ⟶ B ⨿ F))
        (coprod.desc (coprod.inr : F ⟶ B ⨿ F) (g ≫ (coprod.inl : B ⟶ B ⨿ F))) := by
    refine coprod.hom_ext ?_ (coprod.hom_ext ?_ ?_) <;>
      simp only [w898238, Category.assoc, coprod.inl_desc, coprod.inr_desc,
        coprod.inl_desc_assoc, coprod.inr_desc_assoc, coprod.inl_map, coprod.inr_map,
        Category.id_comp]
  exact w148156 _ _ (w898238 A F G) hfac _ w428092

namespace w322038

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]
  (S : w322038 k Y w864074)

theorem w582917 (i : ℕ) :
    S.w673570 (i + 1) =
      w138317 (S.w034668 i) (S.w558126 i) (S.w673570 i) :=
  S.w557306 i

theorem w856273 (j : ℕ) : S.w440371 j = (S.w673570 j).subschemeι := rfl

theorem w619952 (j : ℕ)
    (h : TopologicalSpace.NoetherianSpace ↥(S.v538031 j)) :
    TopologicalSpace.NoetherianSpace ↥(S.w917469 j) :=
  w908836 (S.w440371 j) h

def w210974 (i : ℕ) (h : IsOpen (S.w584232 i)) : (S.w917469 i).Opens :=
  ⟨S.w584232 i, h⟩

theorem w384611 (i : ℕ) (h : IsOpen (S.w584232 i)) :
    ((S.w210974 i h : (S.w917469 i).Opens) : Set ↥(S.w917469 i)) =
      S.w584232 i := rfl

theorem w536298 (i : ℕ) (h : IsOpen (S.w584232 i)) (x : ↥(S.w917469 i)) :
    x ∈ S.w210974 i h ↔ x ∈ S.w584232 i := Iff.rfl

theorem w392781 (i : ℕ) :
    ⇑(S.w440371 i).base '' (S.w584232 i) ⊆
      ((S.w558126 i).support : Set ↥(S.v538031 i)) := by
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.mp hx
  exact ((S.w920117 i C).mp hC).2 (Set.mem_image_of_mem _ hxC)

theorem w244389 (i : ℕ) (_hi : i < S.v725453)
    (hN : TopologicalSpace.NoetherianSpace ↥(S.w917469 i))
    (hN' : TopologicalSpace.NoetherianSpace ↥(S.v538031 (i + 1)))
    (hopen : IsOpen (S.w584232 i)) :
    Set.range ⇑(S.w630109 i).base ⊆
      ((S.w893339 i : (S.w917469 i).Opens) : Set ↥(S.w917469 i)) := by
  have := hN
  have hqc : AlgebraicGeometry.QuasiCompact
      (w547425 (S.w034668 i) (S.w558126 i) (S.w673570 i)) :=
    w167390 _ _ _ hN'
  have w298686 : Topology.IsClosedEmbedding ⇑(S.w440371 i).base :=
    Scheme.Hom.isClosedEmbedding (S.w440371 i)
  have w732625 : ((S.w893339 i : (S.w917469 i).Opens) : Set ↥(S.w917469 i))
      = (S.w584232 i)ᶜ := by
    rw [S.w591710 i, S.w175597 i]
  have w877709 : IsClosed (⇑(S.w440371 i).base ''
      ((S.w893339 i : (S.w917469 i).Opens) : Set ↥(S.w917469 i))) := by
    refine w298686.isClosedMap _ ?_
    rw [w732625]
    exact hopen.isClosed_compl
  have hsub : (((S.w673570 i).support : Set ↥(S.v538031 i)) \
        ((S.w558126 i).support : Set ↥(S.v538031 i)))
      ⊆ ⇑(S.w440371 i).base ''
        ((S.w893339 i : (S.w917469 i).Opens) : Set ↥(S.w917469 i)) := by
    rintro w ⟨hw, hw'⟩
    have w503105 : w ∈ Set.range ⇑(S.w440371 i).base := by
      rw [Scheme.IdealSheafData.range_subschemeι (S.w673570 i)]
      exact hw
    obtain ⟨z, rfl⟩ := w503105
    refine ⟨z, ?_, rfl⟩
    rw [w732625]
    intro hz
    exact hw' (S.w392781 i ⟨z, hz, rfl⟩)
  have w005232 : closure (⇑(S.w034668 i).base ⁻¹'
        (((S.w673570 i).support : Set ↥(S.v538031 i)) \
          ((S.w558126 i).support : Set ↥(S.v538031 i))))
      ⊆ ⇑(S.w034668 i).base ⁻¹' (⇑(S.w440371 i).base ''
        ((S.w893339 i : (S.w917469 i).Opens) : Set ↥(S.w917469 i))) :=
    closure_minimal (Set.preimage_mono hsub)
      (w877709.preimage (S.w034668 i).base.hom.continuous)
  rintro _ ⟨x, rfl⟩
  have h1 : ⇑(S.w440371 (i + 1)).base x ∈
      ((S.w673570 (i + 1)).support : Set ↥(S.v538031 (i + 1))) := by
    rw [← Scheme.IdealSheafData.range_subschemeι (S.w673570 (i + 1))]
    exact Set.mem_range_self x
  rw [S.w557306 i, w805578] at h1
  have h2 := w005232 h1
  have he : ⇑(S.w440371 i).base (⇑(S.w630109 i).base x)
      = ⇑(S.w034668 i).base (⇑(S.w440371 (i + 1)).base x) := by
    have h := congrArg (fun m : S.w917469 (i + 1) ⟶ S.v538031 i => ⇑m.base x) (S.w744473 i)
    simpa using h
  have h3 : ⇑(S.w440371 i).base (⇑(S.w630109 i).base x) ∈
      ⇑(S.w440371 i).base ''
        ((S.w893339 i : (S.w917469 i).Opens) : Set ↥(S.w917469 i)) := by
    rw [he]
    exact h2
  obtain ⟨z, hz, hzeq⟩ := h3
  have w808970 : z = ⇑(S.w630109 i).base x := w298686.injective hzeq
  rw [← w808970]
  exact hz

theorem w601520 (i : ℕ)
    [AlgebraicGeometry.IsReduced (S.w917469 i)]
    (hN : TopologicalSpace.NoetherianSpace ↥(S.w917469 i))
    (hopen : IsOpen (S.w584232 i)) :
    ∃ e : S.w461403 i ≅ Scheme.Opens.toScheme (S.w210974 i hopen),
      e.hom ≫ Scheme.Opens.ι (S.w210974 i hopen) = S.w715223 i := by
  have := hN
  have hC : IsClosed ((S.w210974 i hopen : (S.w917469 i).Opens) :
      Set ↥(S.w917469 i)) := S.w637376 i
  have w379589 : S.w656670 i
      = Scheme.IdealSheafData.vanishingIdeal
          (⟨((S.w210974 i hopen : (S.w917469 i).Opens) : Set ↥(S.w917469 i)), hC⟩ :
            TopologicalSpace.Closeds ↥(S.w917469 i)) := by
    rw [S.w814144 i]
    congr 1
    exact TopologicalSpace.Closeds.ext (S.w175597 i)
  exact w055752 w379589 _
    (w145512 (S.w210974 i hopen) hC)

private theorem w806941 (i : ℕ)
    [AlgebraicGeometry.IsReduced (S.w917469 i)]
    (hN : TopologicalSpace.NoetherianSpace ↥(S.w917469 i))
    (hopen : IsOpen (S.w584232 i))
    (hf : Set.range ⇑(S.w630109 i).base ⊆ Set.range ⇑(S.w893339 i).ι.base)
    (w036682 : w718279 (IsOpenImmersion.lift (S.w893339 i).ι (S.w630109 i) hf)
      ((S.w277288 i).comap (S.w893339 i).ι)) :
    w718279 (coprod.desc (S.w630109 i) (S.w715223 i)) (S.w531818 i) := by
  have := hN
  have w732625 : ((S.w893339 i : (S.w917469 i).Opens) : Set ↥(S.w917469 i))
      = (S.w584232 i)ᶜ := by
    rw [S.w591710 i, S.w175597 i]
  have w102840 : ((S.w210974 i hopen : (S.w917469 i).Opens) : Set ↥(S.w917469 i))
      = S.w584232 i := rfl
  have hcompl : IsCompl (S.w893339 i) (S.w210974 i hopen) := by
    constructor
    · rw [disjoint_iff]
      refine TopologicalSpace.Opens.ext ?_
      rw [TopologicalSpace.Opens.coe_inf, w732625, w102840, TopologicalSpace.Opens.coe_bot]
      exact Set.compl_inter_self _
    · rw [codisjoint_iff]
      refine TopologicalSpace.Opens.ext ?_
      rw [TopologicalSpace.Opens.coe_sup, w732625, w102840, TopologicalSpace.Opens.coe_top]
      exact Set.compl_union_self _
  obtain ⟨e', w681963⟩ := S.w601520 i hN hopen
  have hg : Set.range ⇑(S.w715223 i).base ⊆ Set.range ⇑(S.w210974 i hopen).ι.base := by
    rw [← w681963]
    rintro _ ⟨z, rfl⟩
    exact ⟨⇑e'.hom.base z, by simp⟩
  have w308182 : IsOpenImmersion.lift (S.w210974 i hopen).ι (S.w715223 i) hg = e'.hom := by
    refine (cancel_mono (S.w210974 i hopen).ι).mp ?_
    rw [IsOpenImmersion.lift_fac, w681963]
  have : CategoryTheory.IsIso
      (IsOpenImmersion.lift (S.w210974 i hopen).ι (S.w715223 i) hg) := by
    rw [w308182]
    infer_instance
  have w679236 : TopologicalSpace.NoetherianSpace ↥((S.w893339 i).toScheme) :=
    w058470 (S.w893339 i).ι hN
  have w858904 : TopologicalSpace.NoetherianSpace
      ↥(((S.w277288 i).comap (S.w893339 i).ι).subscheme) :=
    w908836
      ((S.w277288 i).comap (S.w893339 i).ι).subschemeι w679236
  have w094685 : AlgebraicGeometry.QuasiCompact
      ((S.w277288 i).comap (S.w893339 i).ι).subschemeι := inferInstance
  have w423175 : AlgebraicGeometry.QuasiCompact
      (((S.w277288 i).comap (S.w893339 i).ι).subschemeι ≫
        (S.w893339 i).ι) := inferInstance
  have w073787 : (S.w531818 i).comap (S.w893339 i).ι
      = (S.w277288 i).comap (S.w893339 i).ι := by
    rw [S.w007188 i]
    exact w255225 _ _
  have w014727 : (S.w531818 i).comap (S.w210974 i hopen).ι = ⊤ := by
    rw [S.w007188 i]
    refine w764008 _ _ ?_
    intro x hx
    have hx' : ⇑(S.w210974 i hopen).ι.base x ∈
        ((Scheme.Hom.ker (((S.w277288 i).comap (S.w893339 i).ι).subschemeι ≫
          (S.w893339 i).ι)).support : Set ↥(S.w917469 i)) := hx
    rw [Scheme.Hom.support_ker (((S.w277288 i).comap (S.w893339 i).ι).subschemeι ≫
      (S.w893339 i).ι)] at hx'
    have w200469 : Set.range ⇑((((S.w277288 i).comap (S.w893339 i).ι).subschemeι ≫
        (S.w893339 i).ι)).base
        ⊆ ((S.w893339 i : (S.w917469 i).Opens) : Set ↥(S.w917469 i)) := by
      rw [← Scheme.Opens.range_ι (S.w893339 i)]
      rintro _ ⟨z, rfl⟩
      exact ⟨⇑(((S.w277288 i).comap (S.w893339 i).ι).subschemeι).base z, by simp⟩
    have w014740 : IsClosed
        ((S.w893339 i : (S.w917469 i).Opens) : Set ↥(S.w917469 i)) := by
      rw [w732625]
      exact hopen.isClosed_compl
    have hmem := closure_minimal w200469 w014740 hx'
    rw [w732625] at hmem
    refine hmem ?_
    have h0 : ⇑(S.w210974 i hopen).ι.base x ∈
        Set.range ⇑(S.w210974 i hopen).ι.base := Set.mem_range_self x
    rw [Scheme.Opens.range_ι] at h0
    exact h0
  have w642795 : ∀ b : Bool, AlgebraicGeometry.IsOpenImmersion
      (Bool.rec (motive := fun b : Bool =>
          (cond b (S.w893339 i).toScheme (S.w210974 i hopen).toScheme) ⟶ S.w917469 i)
        (S.w210974 i hopen).ι (S.w893339 i).ι b) := by
    intro b
    cases b
    · exact inferInstanceAs
        (AlgebraicGeometry.IsOpenImmersion (S.w210974 i hopen).ι)
    · exact inferInstanceAs (AlgebraicGeometry.IsOpenImmersion (S.w893339 i).ι)
  refine w718279.w834624 _ _
    (fun b : Bool => cond b (S.w893339 i).toScheme (S.w210974 i hopen).toScheme)
    (Bool.rec (motive := fun b : Bool =>
        (cond b (S.w893339 i).toScheme (S.w210974 i hopen).toScheme) ⟶ S.w917469 i)
      (S.w210974 i hopen).ι (S.w893339 i).ι) ?_ ?_
  · intro x
    by_cases hx : x ∈ S.w584232 i
    · refine ⟨false, ?_⟩
      show x ∈ Set.range ⇑(S.w210974 i hopen).ι.base
      rw [Scheme.Opens.range_ι]
      exact hx
    · refine ⟨true, ?_⟩
      show x ∈ Set.range ⇑(S.w893339 i).ι.base
      rw [Scheme.Opens.range_ι, w732625]
      exact hx
  · intro b
    cases b
    · show w718279 (pullback.snd (coprod.desc (S.w630109 i) (S.w715223 i))
        (S.w210974 i hopen).ι) ((S.w531818 i).comap (S.w210974 i hopen).ι)
      rw [w014727]
      obtain ⟨e, he1, _⟩ :=
        w173477 (S.w630109 i) (S.w715223 i) hcompl hf hg
      have : CategoryTheory.IsIso (pullback.snd (coprod.desc (S.w630109 i) (S.w715223 i))
          (S.w210974 i hopen).ι) := by
        rw [← he1]
        infer_instance
      exact w718279.v661334 _
    · show w718279 (pullback.snd (coprod.desc (S.w630109 i) (S.w715223 i))
        (S.w893339 i).ι) ((S.w531818 i).comap (S.w893339 i).ι)
      rw [w073787]
      obtain ⟨e, he1, _⟩ :=
        w349348 (S.w630109 i) (S.w715223 i) hcompl hf hg
      exact w148156 _ _ e.hom he1 _ w036682

theorem w602566 [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j, j ≤ S.v725453 → AlgebraicGeometry.IsNoetherian (S.v538031 j))
    (j : ℕ) (hj : j ≤ S.v725453) :
    AlgebraicGeometry.IsReduced (S.w917469 j) := by
  revert hj
  induction j with
  | zero =>
    intro _
    have := S.w458994
    have hq : AlgebraicGeometry.QuasiCompact (S.emb ≫ S.w481659.isoZero.inv) := inferInstance
    exact w005726 (S.emb ≫ S.w481659.isoZero.inv)
  | succ n ih =>
    intro hj
    have hn : n < S.v725453 := Nat.lt_of_succ_le hj
    have : AlgebraicGeometry.IsReduced (S.w673570 n).subscheme := ih (le_of_lt hn)
    have w832062 : TopologicalSpace.NoetherianSpace ↥(S.v538031 (n + 1)) := by
      have : AlgebraicGeometry.IsNoetherian (S.v538031 (n + 1)) := hN (n + 1) hj
      infer_instance
    have : AlgebraicGeometry.QuasiCompact
        (w547425 (S.w034668 n) (S.w558126 n) (S.w673570 n)) :=
      w167390 _ _ _ w832062
    exact w567066 (S.w034668 n) (S.w558126 n)
      (S.w673570 n) (S.w481659.w836267 n hn)

theorem w999399 (i : ℕ)
    (h : w718279 (coprod.desc (S.w630109 i) (S.w715223 i)) (S.w531818 i)) :
    w718279 (S.v735209 i) (S.w421159 i) := by
  have w094685 : AlgebraicGeometry.QuasiCompact (S.w531818 i).subschemeι := inferInstance
  have w423175 : AlgebraicGeometry.QuasiCompact ((S.w531818 i).subschemeι ≫
      (coprod.inl : S.w917469 i ⟶ S.w755321 i)) := by
    have : AlgebraicGeometry.QuasiCompact
        (coprod.inl : S.w917469 i ⟶ S.w755321 i) := w697049 _ _
    infer_instance
  have hinl : (S.w421159 i).comap (coprod.inl : S.w917469 i ⟶ S.w755321 i)
      = S.w531818 i := by
    rw [S.w580292 i, w568833,
      Scheme.IdealSheafData.ker_subschemeι]
  have hinr : (S.w421159 i).comap (coprod.inr : S.w150375 i ⟶ S.w755321 i) = ⊤ := by
    rw [S.w580292 i]
    exact w177595 _
  exact w357554 (S.w630109 i) (S.w715223 i) (S.w531818 i) (S.w421159 i)
    hinl hinr h

private theorem w121299 (hres : w818840.{u})
    (i : ℕ)
    (hi : i < S.v725453) (w491450 : AlgebraicGeometry.IsNoetherian (S.v538031 i))
    (w631487 : TopologicalSpace.NoetherianSpace ↥(S.w917469 i))
    (hopen : IsOpen (S.w584232 i))
    (hf : Set.range ⇑(S.w630109 i).base ⊆ Set.range ⇑(S.w893339 i).ι.base) :
    w718279 (IsOpenImmersion.lift (S.w893339 i).ι (S.w630109 i) hf)
      ((S.w277288 i).comap (S.w893339 i).ι) := by
  have := w491450
  have := w631487
  have w732625 : ((S.w893339 i : (S.w917469 i).Opens) : Set ↥(S.w917469 i))
      = (S.w584232 i)ᶜ := by
    rw [S.w591710 i, S.w175597 i]
  have w893553 : IsClosed ((S.w893339 i : (S.w917469 i).Opens) :
      Set ↥(S.w917469 i)) := by
    rw [w732625]
    exact hopen.isClosed_compl
  have w429521 : Set.range ⇑(S.w893339 i).ι.base
      = ((S.w893339 i : (S.w917469 i).Opens) : Set ↥(S.w917469 i)) :=
    Scheme.Opens.range_ι _
  have w682047 : AlgebraicGeometry.IsClosedImmersion ((S.w893339 i).ι ≫ S.w440371 i) := by
    refine AlgebraicGeometry.IsClosedImmersion.of_isPreimmersion _ ?_
    have w147230 : IsClosed (⇑(S.w440371 i).base ''
        ((S.w893339 i : (S.w917469 i).Opens) : Set ↥(S.w917469 i))) :=
      (Scheme.Hom.isClosedEmbedding (S.w440371 i)).isClosedMap _ w893553
    have hr : Set.range ⇑((S.w893339 i).ι ≫ S.w440371 i).base
        = ⇑(S.w440371 i).base ''
          ((S.w893339 i : (S.w917469 i).Opens) : Set ↥(S.w917469 i)) := by
      rw [w680935, w429521]
    have hfin : IsClosed (Set.range ⇑((S.w893339 i).ι ≫ S.w440371 i).base) := by
      rw [hr]
      exact w147230
    exact hfin
  have w156518 : ∀ T ∈ irreducibleComponents ↥((S.w893339 i).toScheme),
      ¬ (⇑((S.w893339 i).ι ≫ S.w440371 i).base '' T
        ⊆ ((S.w558126 i).support : Set ↥(S.v538031 i))) := by
    intro T hT hsub
    have w485066 : ⇑(S.w893339 i).ι.base '' T
        ∈ irreducibleComponents ↥(S.w917469 i) := by
      refine w418061 _ (S.w893339 i).ι.isOpenEmbedding ?_ hT
      rw [w429521]
      exact w893553
    have w102701 : ⇑((S.w893339 i).ι ≫ S.w440371 i).base '' T
        = ⇑(S.w440371 i).base '' (⇑(S.w893339 i).ι.base '' T) := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨_, ⟨t, ht, rfl⟩, by simp⟩
      · rintro ⟨z, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨t, ht, by simp⟩
    rw [w102701] at hsub
    have w133684 : ⇑(S.w893339 i).ι.base '' T ∈ S.w480388 i := ⟨w485066, hsub⟩
    obtain ⟨t, ht⟩ := hT.1.1
    have h1 : ⇑(S.w893339 i).ι.base t ∈ S.w584232 i :=
      Set.subset_sUnion_of_mem w133684 ⟨t, ht, rfl⟩
    have h2 : ⇑(S.w893339 i).ι.base t
        ∈ ((S.w893339 i : (S.w917469 i).Opens) : Set ↥(S.w917469 i)) := by
      rw [← w429521]
      exact Set.mem_range_self t
    rw [w732625] at h2
    exact h2 h1
  have w670881 : AlgebraicGeometry.QuasiCompact (S.w440371 i) := inferInstance
  have w226671 : AlgebraicGeometry.QuasiCompact ((S.w893339 i).ι ≫ S.w440371 i) := inferInstance
  have w535117 : ((S.w440371 i ⁻¹ᵁ (S.w558126 i).support.compl :
        (S.w917469 i).Opens) : Set ↥(S.w917469 i))
      ⊆ ((S.w893339 i : (S.w917469 i).Opens) : Set ↥(S.w917469 i)) := by
    intro x hx
    have hx' : ⇑(S.w440371 i).base x
        ∉ ((S.w558126 i).support : Set ↥(S.v538031 i)) := hx
    rw [w732625]
    intro hfr
    exact hx' (S.w392781 i ⟨x, hfr, rfl⟩)
  have w718576 := w307937 (S.w440371 i) (S.w558126 i).support.compl
    (S.w893339 i) w535117
  have w273650 : Scheme.Hom.ker (S.w440371 i) = S.w673570 i :=
    Scheme.IdealSheafData.ker_subschemeι (S.w673570 i)
  have hST : w138317 (S.w034668 i) (S.w558126 i)
      (Scheme.Hom.ker ((S.w893339 i).ι ≫ S.w440371 i)) = S.w673570 (i + 1) := by
    rw [S.w557306 i]
    refine w105971 (S.w034668 i) (S.w558126 i) _ _ ?_
    rw [w718576, w273650]
  have w860526 := hres (S.v538031 i) (S.v538031 (i + 1)) ((S.w893339 i).toScheme)
      ((S.w893339 i).ι ≫ S.w440371 i) (S.w034668 i) (S.w558126 i)
      (S.w481659.w836267 i hi) w156518
  rw [hST] at w860526
  obtain ⟨ψ, w011296, w750863⟩ := w860526
  have : Mono ((S.w893339 i).ι ≫ S.w440371 i) := inferInstance
  have hψ : ψ = IsOpenImmersion.lift (S.w893339 i).ι (S.w630109 i) hf := by
    refine (cancel_mono ((S.w893339 i).ι ≫ S.w440371 i)).mp ?_
    rw [w011296, ← Category.assoc, IsOpenImmersion.lift_fac]
    exact (S.w744473 i).symm
  rw [hψ] at w750863
  rw [Scheme.IdealSheafData.comap_comp] at w750863
  exact w750863

end w322038

def w478839 (A : w940945.{u}) (w246726 : w975425.{u})
    (w937731 : w544082.{u}) (w387345 : w650846.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ),
    i < (w322038.w657387 A w246726 w937731 w387345 k Y w864074).v725453 →
      IsOpen ((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w584232 i)

def w087793 (A : w940945.{u}) (w246726 : w975425.{u})
    (w937731 : w544082.{u}) (w387345 : w650846.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ),
    i ≤ (w322038.w657387 A w246726 w937731 w387345 k Y w864074).v725453 →
      AlgebraicGeometry.IsNoetherian ((w322038.w657387 A w246726 w937731 w387345 k Y w864074).v538031 i)

theorem w544543 (A : w940945.{u})
    (w246726 : w975425.{u})
    (w937731 : w544082.{u}) (w387345 : w650846.{u})
    (hiso : w478839 A w246726 w937731 w387345)
    (w298583 : w087793 A w246726 w937731 w387345)
    (hres : w818840.{u}) :
    w650310 A w246726 w937731 w387345 := by
  intro k _ _ Y w864074 _ _ _ _
  set S := w322038.w657387 A w246726 w937731 w387345 k Y w864074 with w677583
  intro i hi
  have hopen : IsOpen (S.w584232 i) := hiso k Y w864074 i hi
  have w491450 : ∀ j, j ≤ S.v725453 → TopologicalSpace.NoetherianSpace ↥(S.v538031 j) := by
    intro j hj
    have : AlgebraicGeometry.IsNoetherian (S.v538031 j) := w298583 k Y w864074 j hj
    infer_instance
  have w631487 : TopologicalSpace.NoetherianSpace ↥(S.w917469 i) :=
    S.w619952 i (w491450 i (le_of_lt hi))
  have w388331 : AlgebraicGeometry.IsReduced (S.w917469 i) :=
    S.w602566 (fun j hj => w298583 k Y w864074 j hj) i (le_of_lt hi)
  have hf : Set.range ⇑(S.w630109 i).base ⊆ Set.range ⇑(S.w893339 i).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact S.w244389 i hi w631487 (w491450 (i + 1) hi) hopen
  have w036682 := S.w121299 hres i hi (w298583 k Y w864074 i (le_of_lt hi))
    w631487 hopen hf
  rw [S.w439709 i]
  exact S.w999399 i
    (w322038.w806941 S i w631487 hopen hf w036682)

end w947660

end
