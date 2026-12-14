import Mathlib
import R.M92452
import R.M09175
import R.M27521
import R.M59081
import R.M25534
import R.M73586
import R.M47406
import R.M98547
import R.M43716
import R.M66304
import R.M84029
import R.M62918
import R.M21731
import R.M06676
import R.M83389
import R.M83962
import R.M01475
import R.M19847
import R.M20159
import R.M31313
import R.M80076
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace w947660

namespace w534533

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]

variable (S : w534533 k Y w864074)

theorem w842751 (i : ℕ) (hi : i ≤ S.v725453) :
    AlgebraicGeometry.IsNoetherian (S.v538031 i) := by
  have w633072 : IsNoetherianRing ↥(CommRingCat.of k) := by
    show IsNoetherianRing k
    infer_instance
  have hspec : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of k)) :=
    AlgebraicGeometry.isNoetherian_Spec.mpr w633072
  have w767336 : AlgebraicGeometry.IsNoetherian S.w210473 :=
    w811734 S.w398194
  have h0 : AlgebraicGeometry.IsNoetherian (S.w481659.v482225 0) :=
    w458587 S.w481659.isoZero.symm
  revert hi
  induction i with
  | zero =>
    intro _
    exact h0
  | succ n ih =>
    intro hi
    have hn : AlgebraicGeometry.IsNoetherian (S.w481659.v482225 n) :=
      ih (Nat.le_of_succ_le hi)
    exact w090975 (S.w481659.w836267 n hi)

theorem w856273 (j : ℕ) :
    S.w440371 j = (S.w673570 j).subschemeι := rfl

private theorem w908836
    {Z X : Scheme.{u}} (f : Z ⟶ X) [AlgebraicGeometry.IsClosedImmersion f]
    (h : TopologicalSpace.NoetherianSpace ↥X) :
    TopologicalSpace.NoetherianSpace ↥Z := by
  have := h
  have w005232 := AlgebraicGeometry.Scheme.Hom.isClosedEmbedding f
  exact w005232.toIsEmbedding.toIsInducing.noetherianSpace

theorem w619952 (j : ℕ)
    (h : TopologicalSpace.NoetherianSpace ↥(S.v538031 j)) :
    TopologicalSpace.NoetherianSpace ↥(S.w917469 j) :=
  w908836 (S.w673570 j).subschemeι h

theorem w579744 (i : ℕ)
    (h : TopologicalSpace.NoetherianSpace ↥(S.v538031 (i + 1))) :
    AlgebraicGeometry.QuasiCompact
      (w547425 (S.w034668 i) (S.w558126 i) (S.w673570 i)) := by
  have := h
  exact w167390 _ _ _

def w210974 (i : ℕ) (h : IsOpen (S.w584232 i)) : (S.w917469 i).Opens :=
  ⟨S.w584232 i, h⟩

theorem w384611 (i : ℕ) (h : IsOpen (S.w584232 i)) :
    ((S.w210974 i h : (S.w917469 i).Opens) : Set ↥(S.w917469 i)) =
      S.w584232 i := rfl

theorem w638119 (i : ℕ) (h : IsOpen (S.w584232 i))
    (_hn : TopologicalSpace.NoetherianSpace ↥(S.w917469 i)) :
    Disjoint ((S.w210974 i h : (S.w917469 i).Opens) : Set ↥(S.w917469 i))
      ((S.w893339 i : (S.w917469 i).Opens) : Set ↥(S.w917469 i)) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have h1 : x ∈ S.w584232 i := hx
  have h2 : x ∈ closure (S.w584232 i) := subset_closure h1
  exact hx' h2

theorem w993496 (i : ℕ) (h : IsOpen (S.w584232 i))
    (hn : TopologicalSpace.NoetherianSpace ↥(S.w917469 i)) :
    ((S.w210974 i h : (S.w917469 i).Opens) : Set ↥(S.w917469 i)) ∪
        ((S.w893339 i : (S.w917469 i).Opens) : Set ↥(S.w917469 i)) = Set.univ := by
  have := hn
  rw [S.w384611 i h, S.w591710 i, S.w175597 i]
  exact Set.union_compl_self _

theorem w285206 (i : ℕ) (h : IsOpen (S.w584232 i))
    (hn : TopologicalSpace.NoetherianSpace ↥(S.w917469 i)) :
    IsCompl (S.w210974 i h) (S.w893339 i) := by
  have hd := S.w638119 i h hn
  have hu := S.w993496 i h hn
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff]
    refine TopologicalSpace.Opens.ext ?_
    rw [TopologicalSpace.Opens.coe_inf, TopologicalSpace.Opens.coe_bot,
      ← Set.disjoint_iff_inter_eq_empty]
    exact hd
  · rw [codisjoint_iff]
    refine TopologicalSpace.Opens.ext ?_
    rw [TopologicalSpace.Opens.coe_sup, TopologicalSpace.Opens.coe_top]
    exact hu

theorem w711508 (i : ℕ) :
    ((S.w893339 i : (S.w917469 i).Opens) : Set ↥(S.w917469 i)) =
      ((S.w355446 i : TopologicalSpace.Closeds ↥(S.w917469 i)) :
        Set ↥(S.w917469 i))ᶜ := rfl

theorem w870348 (i : ℕ)
    (hn : TopologicalSpace.NoetherianSpace ↥(S.w917469 i))
    (h : IsOpen (S.w584232 i)) :
    IsClosed ((S.w893339 i : (S.w917469 i).Opens) : Set ↥(S.w917469 i)) := by
  have := hn
  have hc : ((S.w893339 i : (S.w917469 i).Opens) : Set ↥(S.w917469 i))
      = (S.w584232 i)ᶜ := by
    rw [S.w711508 i, S.w175597 i]
  rw [hc]
  exact isClosed_compl_iff.mpr h

theorem w392781 (i : ℕ) :
    ⇑(S.w440371 i).base '' (S.w584232 i) ⊆
      ((S.w558126 i).support : Set ↥(S.v538031 i)) := by
  rintro x ⟨y, hy, rfl⟩
  rw [S.w938959 i, Set.mem_sUnion] at hy
  obtain ⟨C, hC, w567796⟩ := hy
  exact ((S.w920117 i C).mp hC).2 ⟨y, w567796, rfl⟩

theorem w600204 (i : ℕ)
    (hn : TopologicalSpace.NoetherianSpace ↥(S.w917469 i))
    (h : IsOpen (S.w584232 i)) :
    ((S.w531818 i).support : Set ↥(S.w917469 i)) ⊆
      ((S.w893339 i : (S.w917469 i).Opens) : Set ↥(S.w917469 i)) := by
  have := hn
  have w734129 : ((S.w893339 i : (S.w917469 i).Opens) : Set ↥(S.w917469 i)) =
      (S.w584232 i)ᶜ := by
    rw [S.w591710 i, S.w175597 i]
  have w423963 := (S.w893339 i).ι.isOpenEmbedding
  have w446949 := w423963.toIsEmbedding.toIsInducing.noetherianSpace
  have w858299 := w908836
    ((S.w277288 i).comap (S.w893339 i).ι).subschemeι w446949
  have hqc : AlgebraicGeometry.QuasiCompact
      (((S.w277288 i).comap (S.w893339 i).ι).subschemeι ≫
        (S.w893339 i).ι) :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hr : Set.range ⇑(S.w893339 i).ι.base =
      ((S.w893339 i : (S.w917469 i).Opens) : Set ↥(S.w917469 i)) :=
    (S.w893339 i).range_ι
  rw [S.w007188 i, Scheme.Hom.support_ker, w734129]
  refine closure_minimal ?_ h.isClosed_compl
  rintro y ⟨z, rfl⟩
  rw [← w734129, ← hr]
  exact ⟨_, rfl⟩

theorem w602566 [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.v725453, AlgebraicGeometry.IsNoetherian (S.v538031 j))
    (i : ℕ) (hi : i ≤ S.v725453) :
    AlgebraicGeometry.IsReduced (S.w917469 i) := by
  revert hi
  induction i with
  | zero =>
    intro _
    have hq : AlgebraicGeometry.QuasiCompact S.emb := inferInstance
    have w423175 : AlgebraicGeometry.QuasiCompact (S.emb ≫ S.w481659.isoZero.inv) :=
      inferInstance
    exact w005726 (S.emb ≫ S.w481659.isoZero.inv)
  | succ n ih =>
    intro hi
    have w418967 : AlgebraicGeometry.IsReduced (S.w673570 n).subscheme :=
      ih (Nat.le_of_succ_le hi)
    have hno : AlgebraicGeometry.IsNoetherian (S.v538031 (n + 1)) := hN (n + 1) hi
    have hqc : AlgebraicGeometry.QuasiCompact
        (w547425 (S.w034668 n) (S.w558126 n) (S.w673570 n)) :=
      w947660.w440212
        (S.w034668 n) (S.w558126 n) (S.w673570 n)
    exact w567066 (S.w034668 n) (S.w558126 n)
      (S.w673570 n) (S.w481659.w836267 n hi)

private theorem w800615 {A B X : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X)
    (V W : Set ↥X) (hdisj : Disjoint V W)
    (ha : ∀ x : ↥A, a.base x ∈ V) (hb : ∀ y : ↥B, b.base y ∈ W) :
    Set.range ⇑(coprod.inl : A ⟶ A ⨿ B).base = ⇑(coprod.desc a b).base ⁻¹' V := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    have h1 : (coprod.desc a b).base ((coprod.inl : A ⟶ A ⨿ B).base z) = a.base z := by
      have h := congrArg (fun f : A ⟶ X => f.base z) (coprod.inl_desc a b)
      exact h
    rw [Set.mem_preimage, h1]
    exact ha z
  · intro z hz
    by_contra w815141
    have hz2 : z ∈ Set.range ⇑(coprod.inr : B ⟶ A ⨿ B).base := by
      rw [w117945]
      exact w815141
    obtain ⟨y, rfl⟩ := hz2
    have h1 : (coprod.desc a b).base ((coprod.inr : B ⟶ A ⨿ B).base y) = b.base y := by
      have h := congrArg (fun f : B ⟶ X => f.base y) (coprod.inr_desc a b)
      exact h
    rw [Set.mem_preimage, h1] at hz
    exact Set.disjoint_left.mp hdisj hz (hb y)

private theorem w710048 {A B X : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X)
    (V W : Set ↥X) (hdisj : Disjoint V W)
    (ha : ∀ x : ↥A, a.base x ∈ V) (hb : ∀ y : ↥B, b.base y ∈ W) :
    Set.range ⇑(coprod.inr : B ⟶ A ⨿ B).base = ⇑(coprod.desc a b).base ⁻¹' W := by
  apply Set.Subset.antisymm
  · rintro _ ⟨y, rfl⟩
    have h1 : (coprod.desc a b).base ((coprod.inr : B ⟶ A ⨿ B).base y) = b.base y := by
      have h := congrArg (fun f : B ⟶ X => f.base y) (coprod.inr_desc a b)
      exact h
    rw [Set.mem_preimage, h1]
    exact hb y
  · intro z hz
    rw [w117945]
    intro w147078
    obtain ⟨x, rfl⟩ := w147078
    have h1 : (coprod.desc a b).base ((coprod.inl : A ⟶ A ⨿ B).base x) = a.base x := by
      have h := congrArg (fun f : A ⟶ X => f.base x) (coprod.inl_desc a b)
      exact h
    rw [Set.mem_preimage, h1] at hz
    exact Set.disjoint_left.mp hdisj (ha x) hz

private theorem w619149 {X : Scheme.{u}}
    [AlgebraicGeometry.IsReduced X] (C : X.Opens)
    (hC : IsClosed ((C : Set ↥X))) (J : X.IdealSheafData)
    (w513829 : J = Scheme.IdealSheafData.vanishingIdeal
      (⟨(C : Set ↥X), hC⟩ : TopologicalSpace.Closeds ↥X)) :
    ∃ e : J.subscheme ≅ C.toScheme, e.hom ≫ C.ι = J.subschemeι := by
  subst w513829
  exact w145512 C hC

private theorem w041094 {X X₁ S₀ : Scheme.{u}} (j : S₀ ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] [Mono j]
    [AlgebraicGeometry.IsLocallyNoetherian X₁] (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (hπ : w718279 π Z) (D : X.IdealSheafData) (hD : Scheme.Hom.ker j = D)
    (q : (w138317 π Z D).subscheme ⟶ S₀)
    (hq : q ≫ j = (w138317 π Z D).subschemeι ≫ π) :
    w718279 q (Z.comap j) := by
  subst hD
  have h2 := w528710 j π Z
  have h3 : q = w004064 j π Z := by
    rw [← cancel_mono j, hq, h2]
  rw [h3]
  exact w990697 j π Z hπ

private theorem w984380 {A A' F : Scheme.{u}} (g : A' ⟶ A) (j : F ⟶ A)
    (I : A.IdealSheafData) (V W : A.Opens)
    (hdisj : Disjoint ((V : Set ↥A)) ((W : Set ↥A)))
    (hcov : (V : Set ↥A) ∪ (W : Set ↥A) = Set.univ)
    (hgV : ∀ x : ↥A', g.base x ∈ (V : Set ↥A))
    (w436931 : ∀ y : ↥F, j.base y ∈ (W : Set ↥A))
    (e : F ≅ W.toScheme) (he : e.hom ≫ W.ι = j)
    (w458667 : I.comap W.ι = ⊤)
    (w769639 : A' ⟶ V.toScheme) (w247319 : w769639 ≫ V.ι = g)
    (w289653 : w718279 w769639 (I.comap V.ι)) :
    w718279 (coprod.desc g j) I := by
  have w573582 : Set.range ⇑(coprod.inl : A' ⟶ A' ⨿ F).base
      = Set.range ⇑(coprod.desc g j ⁻¹ᵁ V).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact w800615 g j _ _ hdisj hgV w436931
  have w227885 : Set.range ⇑(coprod.inr : F ⟶ A' ⨿ F).base
      = Set.range ⇑(coprod.desc g j ⁻¹ᵁ W).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact w710048 g j _ _ hdisj hgV w436931
  obtain ⟨δ, hδ⟩ : ∃ δ : A' ≅ (coprod.desc g j ⁻¹ᵁ V).toScheme,
      δ.hom ≫ (coprod.desc g j ⁻¹ᵁ V).ι = (coprod.inl : A' ⟶ A' ⨿ F) :=
    ⟨IsOpenImmersion.isoOfRangeEq _ _ w573582, IsOpenImmersion.isoOfRangeEq_hom_fac _ _ w573582⟩
  obtain ⟨ε, hε⟩ : ∃ ε : F ≅ (coprod.desc g j ⁻¹ᵁ W).toScheme,
      ε.hom ≫ (coprod.desc g j ⁻¹ᵁ W).ι = (coprod.inr : F ⟶ A' ⨿ F) :=
    ⟨IsOpenImmersion.isoOfRangeEq _ _ w227885, IsOpenImmersion.isoOfRangeEq_hom_fac _ _ w227885⟩
  have w593734 : δ.hom ≫ (coprod.desc g j ∣_ V) = w769639 := by
    rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hδ,
      coprod.inl_desc, w247319]
  have w362322 : ε.hom ≫ (coprod.desc g j ∣_ W) = e.hom := by
    rw [← cancel_mono W.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hε,
      coprod.inr_desc, he]
  have hV : w718279 (coprod.desc g j ∣_ V) (I.comap V.ι) := by
    have hb := w289653.w361433 δ.symm
    rw [← w593734, Iso.symm_hom, Iso.inv_hom_id_assoc] at hb
    exact hb
  have w430692 : IsIso (coprod.desc g j ∣_ W) := by
    have hw : (coprod.desc g j ∣_ W) = ε.inv ≫ e.hom := by
      rw [← w362322, Iso.inv_hom_id_assoc]
    rw [hw]
    infer_instance
  have hW : w718279 (coprod.desc g j ∣_ W) (I.comap W.ι) := by
    rw [w458667]
    exact w718279.v661334 _
  have w642795 : ∀ b : Bool,
      IsOpenImmersion (Bool.rec (motive := fun b =>
        (Bool.rec (motive := fun _ => Scheme.{u}) V.toScheme W.toScheme b) ⟶ A) V.ι W.ι b) := by
    intro b
    cases b
    · exact (inferInstance : IsOpenImmersion V.ι)
    · exact (inferInstance : IsOpenImmersion W.ι)
  refine w718279.w834624 (coprod.desc g j) I
      (fun b : Bool => Bool.rec (motive := fun _ => Scheme.{u}) V.toScheme W.toScheme b)
      (fun b : Bool => Bool.rec (motive := fun b =>
        (Bool.rec (motive := fun _ => Scheme.{u}) V.toScheme W.toScheme b) ⟶ A) V.ι W.ι b) ?_ ?_
  · intro x
    by_cases hx : x ∈ (V : Set ↥A)
    · refine ⟨false, ?_⟩
      show x ∈ Set.range ⇑V.ι.base
      rw [Scheme.Opens.range_ι]
      exact hx
    · refine ⟨true, ?_⟩
      show x ∈ Set.range ⇑W.ι.base
      rw [Scheme.Opens.range_ι]
      have hxu : x ∈ (V : Set ↥A) ∪ (W : Set ↥A) := by rw [hcov]; trivial
      exact hxu.resolve_left hx
  · intro b
    cases b
    · show w718279 (pullback.snd (coprod.desc g j) V.ι) (I.comap V.ι)
      have hb := hV.w361433 (pullbackRestrictIsoRestrict (coprod.desc g j) V)
      rwa [pullbackRestrictIsoRestrict_hom_morphismRestrict] at hb
    · show w718279 (pullback.snd (coprod.desc g j) W.ι) (I.comap W.ι)
      have hb := hW.w361433 (pullbackRestrictIsoRestrict (coprod.desc g j) W)
      rwa [pullbackRestrictIsoRestrict_hom_morphismRestrict] at hb

theorem w806941 [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.QuasiCompact w864074] (i : ℕ) (hi : i < S.v725453)
    (h : IsOpen (S.w584232 i))
    (hN : ∀ j ≤ S.v725453, AlgebraicGeometry.IsNoetherian (S.v538031 j)) :
    w718279 (coprod.desc (S.w630109 i) (S.w715223 i)) (S.w531818 i) := by
  have w143865 : AlgebraicGeometry.IsNoetherian (S.v538031 i) := hN i hi.le
  have hn1 : AlgebraicGeometry.IsNoetherian (S.v538031 (i + 1)) := hN (i + 1) hi
  have w037765 : TopologicalSpace.NoetherianSpace ↥(S.v538031 i) := inferInstance
  have w796206 : TopologicalSpace.NoetherianSpace ↥(S.v538031 (i + 1)) := inferInstance
  have w373290 : TopologicalSpace.NoetherianSpace ↥(S.w917469 i) :=
    S.w619952 i w037765
  have w788958 : TopologicalSpace.NoetherianSpace ↥(S.w917469 (i + 1)) :=
    S.w619952 (i + 1) w796206
  have w418967 : AlgebraicGeometry.IsReduced (S.w917469 i) :=
    S.w602566 hN i hi.le
  have w087904 : AlgebraicGeometry.QuasiCompact
      (w547425 (S.w034668 i) (S.w558126 i) (S.w673570 i)) :=
    S.w579744 i w796206
  have hUc : IsClosed ((S.w210974 i h : (S.w917469 i).Opens) : Set ↥(S.w917469 i)) := by
    rw [S.w384611 i h]
    exact S.w637376 i
  have hFI : S.w656670 i
      = Scheme.IdealSheafData.vanishingIdeal
          (⟨((S.w210974 i h : (S.w917469 i).Opens) : Set ↥(S.w917469 i)), hUc⟩ :
            TopologicalSpace.Closeds ↥(S.w917469 i)) := by
    rw [S.w814144 i]
    congr 1
    refine TopologicalSpace.Closeds.ext ?_
    show ((S.w355446 i : TopologicalSpace.Closeds ↥(S.w917469 i)) :
        Set ↥(S.w917469 i)) =
      ((S.w210974 i h : (S.w917469 i).Opens) : Set ↥(S.w917469 i))
    rw [S.w175597 i, S.w384611 i h]
  obtain ⟨e, he⟩ := w619149 (S.w210974 i h) hUc
    (S.w656670 i) hFI
  have w273443 : w718279 (S.w630109 i) (S.w277288 i) := by
    have hln : AlgebraicGeometry.IsLocallyNoetherian (S.v538031 (i + 1)) := inferInstance
    have hmono : Mono (S.w440371 i) := inferInstance
    exact w041094 (S.w440371 i) (S.w034668 i) (S.w558126 i)
      (S.w481659.w836267 i hi) (S.w673570 i) (by simp) (S.w630109 i)
      (S.w744473 i)
  have w030833 : ∀ x : ↥(S.w917469 (i + 1)),
      (S.w630109 i).base x ∈
        ((S.w893339 i : (S.w917469 i).Opens) : Set ↥(S.w917469 i)) := by
    have w708848 : IsClosed ((S.w893339 i : (S.w917469 i).Opens) : Set ↥(S.w917469 i)) :=
      S.w870348 i w373290 h
    have w530247 : IsClosed (⇑(S.w440371 i).base ''
        ((S.w893339 i : (S.w917469 i).Opens) : Set ↥(S.w917469 i))) :=
      (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding (S.w440371 i)).isClosedMap _ w708848
    have hsub : (((S.w673570 i).support : Set ↥(S.v538031 i)) \
          ((S.w558126 i).support : Set ↥(S.v538031 i)))
        ⊆ ⇑(S.w440371 i).base ''
            ((S.w893339 i : (S.w917469 i).Opens) : Set ↥(S.w917469 i)) := by
      rintro y ⟨hy, hy2⟩
      rw [← Scheme.IdealSheafData.range_subschemeι] at hy
      obtain ⟨z, rfl⟩ := hy
      refine ⟨z, ?_, rfl⟩
      by_contra hz
      refine absurd (S.w392781 i ⟨z, ?_, rfl⟩) hy2
      have hz' : z ∈ ((S.w355446 i : TopologicalSpace.Closeds ↥(S.w917469 i)) :
          Set ↥(S.w917469 i)) := by
        by_contra hz2
        exact hz (by rw [S.w591710 i]; exact hz2)
      rw [S.w175597 i] at hz'
      exact hz'
    intro x
    have h1 : (S.w440371 (i + 1)).base x ∈
        ((S.w673570 (i + 1)).support : Set ↥(S.v538031 (i + 1))) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨x, rfl⟩
    rw [S.w557306 i,
      w805578 (S.w034668 i) (S.w558126 i) (S.w673570 i)] at h1
    have h2 : closure (⇑(S.w034668 i).base ⁻¹'
          (((S.w673570 i).support : Set ↥(S.v538031 i)) \
            ((S.w558126 i).support : Set ↥(S.v538031 i))))
        ⊆ ⇑(S.w034668 i).base ⁻¹' (⇑(S.w440371 i).base ''
            ((S.w893339 i : (S.w917469 i).Opens) : Set ↥(S.w917469 i))) :=
      closure_minimal (Set.preimage_mono hsub)
        (w530247.preimage (S.w034668 i).base.hom.continuous)
    obtain ⟨v, w573381, w058217⟩ := h2 h1
    have h3 : (S.w440371 i).base ((S.w630109 i).base x)
        = (S.w034668 i).base ((S.w440371 (i + 1)).base x) := by
      have hc := congrArg (fun f : S.w917469 (i + 1) ⟶ S.v538031 i => f.base x)
        (S.w744473 i)
      simpa using hc
    have h4 : (S.w440371 i).base v = (S.w440371 i).base ((S.w630109 i).base x) := by
      rw [h3, w058217]
    have h5 := (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding (S.w440371 i)).injective h4
    rw [← h5]
    exact w573381
  have w446229 : Set.range ⇑(𝟙 (S.w917469 (i + 1))).base
      = Set.range ⇑(S.w630109 i ⁻¹ᵁ (S.w893339 i)).ι.base := by
    rw [Scheme.Opens.range_ι]
    have hA : Set.range ⇑(𝟙 (S.w917469 (i + 1))).base = Set.univ := by simp
    rw [hA]
    symm
    rw [Set.eq_univ_iff_forall]
    intro z
    exact w030833 z
  obtain ⟨ζ, hζ⟩ : ∃ ζ : S.w917469 (i + 1) ≅ (S.w630109 i ⁻¹ᵁ (S.w893339 i)).toScheme,
      ζ.hom ≫ (S.w630109 i ⁻¹ᵁ (S.w893339 i)).ι = 𝟙 (S.w917469 (i + 1)) :=
    ⟨IsOpenImmersion.isoOfRangeEq _ _ w446229, IsOpenImmersion.isoOfRangeEq_hom_fac _ _ w446229⟩
  have w247319 : (ζ.hom ≫ (S.w630109 i ∣_ (S.w893339 i))) ≫ (S.w893339 i).ι
      = S.w630109 i := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hζ, Category.id_comp]
  have w446949 : TopologicalSpace.NoetherianSpace ↥((S.w893339 i).toScheme) :=
    ((S.w893339 i).ι.isOpenEmbedding).toIsEmbedding.toIsInducing.noetherianSpace
  have w858299 : TopologicalSpace.NoetherianSpace
      ↥(((S.w277288 i).comap (S.w893339 i).ι).subscheme) :=
    w908836
      ((S.w277288 i).comap (S.w893339 i).ι).subschemeι w446949
  have w094685 : AlgebraicGeometry.QuasiCompact
      (((S.w277288 i).comap (S.w893339 i).ι).subschemeι) :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have w423175 : AlgebraicGeometry.QuasiCompact
      ((((S.w277288 i).comap (S.w893339 i).ι).subschemeι) ≫
        (S.w893339 i).ι) :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have w608196 : (S.w531818 i).comap (S.w893339 i).ι
      = (S.w277288 i).comap (S.w893339 i).ι := by
    rw [S.w007188 i]
    exact w255225 _ _
  have w072631 : w718279 (ζ.hom ≫ (S.w630109 i ∣_ (S.w893339 i)))
      ((S.w531818 i).comap (S.w893339 i).ι) := by
    rw [w608196]
    exact (w273443.v243971 (S.w893339 i)).w361433 ζ
  have w458667 : (S.w531818 i).comap (S.w210974 i h).ι = ⊤ := by
    refine w764008 _ _ ?_
    intro x hx
    have h1 : (S.w210974 i h).ι.base x ∈
        ((S.w893339 i : (S.w917469 i).Opens) : Set ↥(S.w917469 i)) :=
      S.w600204 i w373290 h hx
    have h2 : (S.w210974 i h).ι.base x ∈
        ((S.w210974 i h : (S.w917469 i).Opens) : Set ↥(S.w917469 i)) := by
      rw [← Scheme.Opens.range_ι]
      exact ⟨x, rfl⟩
    exact Set.disjoint_left.mp (S.w638119 i h w373290) h2 h1
  refine w984380 (S.w630109 i) (S.w715223 i) (S.w531818 i)
      (S.w893339 i) (S.w210974 i h) ((S.w638119 i h w373290).symm)
      ?_ w030833 ?_ e he w458667 (ζ.hom ≫ (S.w630109 i ∣_ (S.w893339 i))) w247319 w072631
  · rw [Set.union_comm]
    exact S.w993496 i h w373290
  · intro y
    have hy : (S.w715223 i).base y ∈ Set.range ⇑(S.w210974 i h).ι.base := by
      refine ⟨e.hom.base y, ?_⟩
      have hc := congrArg (fun f : (S.w656670 i).subscheme ⟶ S.w917469 i => f.base y) he
      simpa using hc
    rwa [Scheme.Opens.range_ι] at hy

private def w085586 (A F T : Scheme.{u}) : A ⨿ (T ⨿ F) ⟶ (A ⨿ F) ⨿ T :=
  coprod.desc ((coprod.inl : A ⟶ A ⨿ F) ≫ (coprod.inl : A ⨿ F ⟶ (A ⨿ F) ⨿ T))
    (coprod.desc (coprod.inr : T ⟶ (A ⨿ F) ⨿ T)
      ((coprod.inr : F ⟶ A ⨿ F) ≫ (coprod.inl : A ⨿ F ⟶ (A ⨿ F) ⨿ T)))

private def w426718 (A F T : Scheme.{u}) : (A ⨿ F) ⨿ T ⟶ A ⨿ (T ⨿ F) :=
  coprod.desc
    (coprod.desc (coprod.inl : A ⟶ A ⨿ (T ⨿ F))
      ((coprod.inr : F ⟶ T ⨿ F) ≫ (coprod.inr : T ⨿ F ⟶ A ⨿ (T ⨿ F))))
    ((coprod.inl : T ⟶ T ⨿ F) ≫ (coprod.inr : T ⨿ F ⟶ A ⨿ (T ⨿ F)))

private def w400200 (A F T : Scheme.{u}) : A ⨿ (T ⨿ F) ≅ (A ⨿ F) ⨿ T where
  hom := w085586 A F T
  inv := w426718 A F T
  hom_inv_id := by
    refine coprod.hom_ext ?_ ?_
    · simp [w085586, w426718, coprod.inl_desc, coprod.inr_desc]
    · refine coprod.hom_ext ?_ ?_ <;>
        simp [w085586, w426718, coprod.inl_desc, coprod.inr_desc]
  inv_hom_id := by
    refine coprod.hom_ext ?_ ?_
    · refine coprod.hom_ext ?_ ?_ <;>
        simp [w085586, w426718, coprod.inl_desc, coprod.inr_desc]
    · simp [w085586, w426718, coprod.inl_desc, coprod.inr_desc]

private theorem w790189 (A F T : Scheme.{u}) :
    (w400200 A F T).hom = w085586 A F T := rfl

theorem w999399 (i : ℕ)
    (h : w718279 (coprod.desc (S.w630109 i) (S.w715223 i)) (S.w531818 i)) :
    w718279 (S.v735209 i) (S.w421159 i) := by
  have w094685 : AlgebraicGeometry.QuasiCompact (S.w531818 i).subschemeι := inferInstance
  have w423175 : AlgebraicGeometry.QuasiCompact
      ((S.w531818 i).subschemeι ≫
        (coprod.inl : S.w917469 i ⟶ S.w755321 i)) := inferInstance
  have w441061 : Scheme.Hom.ker (S.w531818 i).subschemeι = S.w531818 i := by simp
  have hl : (S.w421159 i).comap (coprod.inl : S.w917469 i ⟶ S.w755321 i)
      = S.w531818 i := by
    rw [S.w580292 i,
      w568833 (Y := S.w150375 i) (S.w531818 i).subschemeι, w441061]
  have hr : (S.w421159 i).comap (coprod.inr : S.w150375 i ⟶ S.w755321 i) = ⊤ := by
    rw [S.w580292 i,
      w177595 (Y := S.w150375 i) (S.w531818 i).subschemeι]
  have h₁ : w718279 (coprod.desc (S.w630109 i) (S.w715223 i))
      ((S.w421159 i).comap (coprod.inl : S.w917469 i ⟶ S.w755321 i)) := by
    rw [hl]; exact h
  have h₂ : w718279 (𝟙 (S.w150375 i))
      ((S.w421159 i).comap (coprod.inr : S.w150375 i ⟶ S.w755321 i)) := by
    rw [hr]; exact w897332 _
  have w428092 := w718279.v058092 h₁ h₂
  have hcomp :
      (w400200 (S.w917469 (i + 1)) (S.w461403 i) (S.w150375 i)).hom ≫
          coprod.map (coprod.desc (S.w630109 i) (S.w715223 i)) (𝟙 (S.w150375 i)) =
        S.v735209 i := by
    refine coprod.hom_ext ?_ ?_
    · simp [w790189, w085586, w534533.v735209,
        coprod.inl_desc, coprod.inr_desc]
    · refine coprod.hom_ext ?_ ?_ <;>
        simp [w790189, w085586, w534533.v735209,
          coprod.inl_desc, coprod.inr_desc]
  have hfin := w428092.w361433
    (w400200 (S.w917469 (i + 1)) (S.w461403 i) (S.w150375 i))
  rw [hcomp] at hfin
  exact hfin

end w534533

def w534533.w920670 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {w864074 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType w864074] (S : w534533 k Y w864074) : Prop :=
  ∀ i < S.v725453, IsOpen (S.w584232 i)

def w534533.w291486 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {w864074 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType w864074] (S : w534533 k Y w864074) : Prop :=
  ∀ i ≤ S.v725453, AlgebraicGeometry.IsNoetherian (S.v538031 i)

theorem w716028 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] (S : w534533 k Y w864074)
    (hiso : w534533.w920670 S) (w298583 : w534533.w291486 S) :
    S.w336351 := by
  intro i hi
  rw [S.w439709 i]
  exact w534533.w999399 S i
    (w534533.w806941 S i hi (hiso i hi) w298583)

def w161826 (A : w940945.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : w716446 k Y w864074),
    w534533.w920670 (D.w386473 A)

theorem w572158 (A : w940945.{u}) (k : Type u) [Field k] [CharZero k]
    (Y : Scheme.{u}) (w864074 : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType w864074] [AlgebraicGeometry.QuasiCompact w864074]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    (D : w716446 k Y w864074) :
    w534533.w291486 (D.w386473 A) := by
  intro i hi
  exact w534533.w842751 (D.w386473 A) i hi

theorem w210577 (A : w940945.{u}) (h : w161826 A) :
    w676762 A := by
  intro k _ _ Y w864074 _ _ _ _ D
  exact w716028 (D.w386473 A) (h k Y w864074 D)
    (w572158 A k Y w864074 D)

def w340418 {X Z : Scheme.{u}} (f : Z ⟶ X) (C : Set ↥Z) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    (⟨closure (⇑f.base '' C), isClosed_closure⟩ : TopologicalSpace.Closeds ↥X)

theorem w117595 {X Z : Scheme.{u}} (f : Z ⟶ X) (C : Set ↥Z) :
    w340418 f C =
      Scheme.IdealSheafData.vanishingIdeal
        (⟨closure (⇑f.base '' C), isClosed_closure⟩ : TopologicalSpace.Closeds ↥X) := rfl

theorem w624028 {X Z : Scheme.{u}} (f : Z ⟶ X) (C : Set ↥Z) :
    ((w340418 f C).support : Set ↥X) = closure (⇑f.base '' C) := by
  rw [w117595]
  exact Scheme.IdealSheafData.coe_support_vanishingIdeal
    (⟨closure (⇑f.base '' C), isClosed_closure⟩ : TopologicalSpace.Closeds ↥X)

theorem w918975 {X Z : Scheme.{u}} (f : Z ⟶ X) (C : Set ↥Z)
    (hC : IsClosed (⇑f.base '' C)) :
    ((w340418 f C).support : Set ↥X) = ⇑f.base '' C := by
  rw [w624028 f C, hC.closure_eq]

theorem w236706 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (C : Set ↥X)
    (hC : C ∈ irreducibleComponents ↥X) : IsClopen C :=
  w199457 p inferInstance hC

theorem w935587 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (C : Set ↥X) (hC : IsClopen C) :
    AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal
        (⟨C, hC.isClosed⟩ : TopologicalSpace.Closeds ↥X)).subschemeι ≫ p) := by
  have w773217 : AlgebraicGeometry.IsReduced X := w235615 p
  obtain ⟨e, he⟩ := w145512
    (⟨C, hC.isOpen⟩ : X.Opens) hC.isClosed
  have key : AlgebraicGeometry.Smooth
      ((e.hom ≫ Scheme.Opens.ι (⟨C, hC.isOpen⟩ : X.Opens)) ≫ p) := inferInstance
  rw [he] at key
  exact key

namespace w534533

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]

variable (S : w534533 k Y w864074)

def w065347 (i : ℕ) : S.v538031 i ⟶ Spec (CommRingCat.of k) :=
  S.w481659.w011900 i ≫ S.w398194

theorem w154857 (i : ℕ) :
    S.w065347 i = S.w481659.w011900 i ≫ S.w398194 := rfl

def w144984 (i : ℕ) : S.w917469 i ⟶ Spec (CommRingCat.of k) :=
  S.w440371 i ≫ S.w065347 i

theorem w292209 (i : ℕ) :
    S.w144984 i = S.w440371 i ≫ S.w065347 i := rfl

theorem w676680 (i : ℕ) (hi : i ≤ S.v725453) :
    AlgebraicGeometry.LocallyOfFiniteType (S.w065347 i) := by
  have key : ∀ j : ℕ, j ≤ S.v725453 →
      AlgebraicGeometry.LocallyOfFiniteType (S.w481659.w011900 j) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [w129261.w019596]
      infer_instance
    | succ n ih =>
      intro hn
      have hft : AlgebraicGeometry.LocallyOfFiniteType (S.w481659.w011900 n) :=
        ih (Nat.le_of_succ_le hn)
      have hno : AlgebraicGeometry.IsNoetherian (S.v538031 n) :=
        S.w842751 n (Nat.le_of_succ_le hn)
      have w031074 : AlgebraicGeometry.IsProper (S.w481659.w058096 n) :=
        w970243 (S.v538031 n) (S.v538031 (n + 1)) (S.w481659.w058096 n)
          (S.w558126 n) (S.w481659.w836267 n hn)
      have w566307 : AlgebraicGeometry.LocallyOfFiniteType (S.w481659.w058096 n) :=
        inferInstance
      rw [w129261.w877406]
      infer_instance
  have := key i hi
  rw [S.w154857 i]
  infer_instance

theorem w084584 (i : ℕ) (hi : i ≤ S.v725453) :
    AlgebraicGeometry.LocallyOfFiniteType (S.w144984 i) := by
  have w378092 : AlgebraicGeometry.LocallyOfFiniteType (S.w065347 i) :=
    S.w676680 i hi
  have hι : AlgebraicGeometry.LocallyOfFiniteType (S.w440371 i) := inferInstance
  rw [S.w292209 i]
  infer_instance

end w534533

end w947660

end
