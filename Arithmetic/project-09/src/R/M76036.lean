import Mathlib
import R.M25534
import R.M73586
import R.M29553
import R.M02424
import R.M86067
import R.M04974
import R.M91027
import R.M37445
import R.M42939
import R.M20838
import R.M19847
import R.M99152
import R.M25883
import R.M37177

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

theorem w293336 {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type u} (s : Finset ι)
    (F : ι → Y.IdealSheafData) :
    (⨆ i ∈ s, F i).comap f = ⨆ i ∈ s, (F i).comap f := by
  classical
  refine Finset.induction_on s ?_ ?_
  · have h1 : (⨆ i ∈ (∅ : Finset ι), F i) = ⊥ := by simp
    have h2 : (⨆ i ∈ (∅ : Finset ι), (F i).comap f) = ⊥ := by simp
    rw [h1, h2]
    rw [Scheme.IdealSheafData.comap_bot]
  · intro a t _ ih
    rw [Finset.iSup_insert, Finset.iSup_insert,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_sup, ih]

private theorem w350422 {X Y : Scheme.{u}} (f : X ⟶ Y) {n : ℕ}
    (s : Finset (Fin n)) (F : Fin n → Y.IdealSheafData) :
    (⨆ i ∈ s, F i).comap f = ⨆ i ∈ s, (F i).comap f :=
  (Scheme.IdealSheafData.map_gc f).l_iSup₂

private theorem w548311 (T : w933046.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (j : Fin T.boundary.length) :
    (T.w375917 Y k' q g).boundary.get (w093709 T Y k' q g j)
      = (T.boundary.get j).comap g := by
  have h : (T.w375917 Y k' q g).boundary.get (w093709 T Y k' q g j)
      = (T.boundary.map fun D => D.comap g).get
          (Fin.cast (w933046.w277430 T Y k' q g).symm j) := rfl
  rw [h]
  simp only [List.get_eq_getElem, List.getElem_map]
  rfl

theorem w308467 (T : w933046.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (J : Finset (Fin T.boundary.length)) :
    w265349 (T.w375917 Y k' q g).boundary (J.image (w093709 T Y k' q g)) =
      (w265349 T.boundary J).comap g := by
  rw [w303932, w303932, w350422]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun j' => iSup_le fun hj' => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hj'
    rw [w548311]
    exact le_iSup_of_le j (le_iSup_of_le hj le_rfl)
  · refine iSup_le fun j => iSup_le fun hj => ?_
    rw [← w548311 T Y k' q g j]
    exact le_iSup_of_le (w093709 T Y k' q g j)
      (le_iSup_of_le (Finset.mem_image_of_mem _ hj) le_rfl)

theorem w030150 (T : w933046.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (J : Finset (Fin T.boundary.length)) :
    (↑(w265349 (T.w375917 Y k' q g).boundary
          (J.image (w093709 T Y k' q g))).support :
        Set ↥(T.w375917 Y k' q g).scheme) =
      ⇑g ⁻¹' (↑(w265349 T.boundary J).support : Set ↥T.scheme) := by
  have h : w265349 (T.w375917 Y k' q g).boundary (J.image (w093709 T Y k' q g))
      = (w265349 T.boundary J).comap g := w308467 T Y k' q g J
  have h2 : (↑((w265349 T.boundary J).comap g).support : Set ↥Y)
      = ⇑g ⁻¹' (↑(w265349 T.boundary J).support : Set ↥T.scheme) :=
    v965450 g (w265349 T.boundary J)
  rw [h]
  exact h2

theorem w098705 (T : w933046.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (J : Finset (Fin T.boundary.length)) (C' : Set ↥Y) :
    C' ∈ v932612 (T.w375917 Y k' q g).boundary (J.image (w093709 T Y k' q g)) ↔
      w127129 C' (⇑g ⁻¹' (↑(w265349 T.boundary J).support : Set ↥T.scheme)) := by
  have h1 := w050688 (T.w375917 Y k' q g).boundary
      (J.image (w093709 T Y k' q g)) C'
  rw [w030150 T Y k' q g J] at h1
  exact h1

theorem w127129.v468056 {Y : Scheme.{u}} {C S : Set ↥Y} (h : w127129 C S)
    (hS : IsClosed S) : IsClosed C := by
  have h' : IsIrreducible C ∧ C ⊆ S ∧
      ∀ C' : Set ↥Y, IsIrreducible C' → C ⊆ C' → C' ⊆ S → C' = C := h
  obtain ⟨hirr, hCS, hmax⟩ := h'
  have w005232 : closure C = C :=
    hmax (closure C) hirr.closure subset_closure (hS.closure_subset_iff.mpr hCS)
  exact closure_eq_iff_isClosed.mp w005232

theorem w127129.w115223 {Y : Scheme.{u}} {C S : Set ↥Y}
    (h : w127129 C S) (hS : IsClosed S) :
    ∃ ξ : ↥Y, IsGenericPoint ξ C := by
  obtain ⟨hirr, hsub, hmax⟩ := h
  have w005232 : closure C = C :=
    hmax (closure C) hirr.closure subset_closure (hS.closure_subset_iff.mpr hsub)
  have w646953 : IsClosed C := closure_eq_iff_isClosed.mp w005232
  exact QuasiSober.sober hirr w646953

private theorem w581315 {α : Type u} [TopologicalSpace α]
    (c : Set (Set α)) (hcc : IsChain (· ⊆ ·) c)
    (hirr : ∀ t ∈ c, IsPreirreducible t) : IsPreirreducible (⋃₀ c) := by
  intro u v hu w573381 w288221 w865456
  obtain ⟨x, hxU, hxu⟩ := w288221
  obtain ⟨y, hyU, hyv⟩ := w865456
  obtain ⟨t₁, w877343, w174556⟩ := Set.mem_sUnion.mp hxU
  obtain ⟨t₂, w503116, w893291⟩ := Set.mem_sUnion.mp hyU
  rcases eq_or_ne t₁ t₂ with rfl | w713276
  · obtain ⟨z, hzt, w191316⟩ := hirr t₁ w877343 u v hu w573381 ⟨x, w174556, hxu⟩ ⟨y, w893291, hyv⟩
    exact ⟨z, Set.mem_sUnion.mpr ⟨t₁, w877343, hzt⟩, w191316⟩
  · rcases hcc w877343 w503116 w713276 with h | h
    · obtain ⟨z, hzt, w191316⟩ := hirr t₂ w503116 u v hu w573381 ⟨x, h w174556, hxu⟩ ⟨y, w893291, hyv⟩
      exact ⟨z, Set.mem_sUnion.mpr ⟨t₂, w503116, hzt⟩, w191316⟩
    · obtain ⟨z, hzt, w191316⟩ := hirr t₁ w877343 u v hu w573381 ⟨x, w174556, hxu⟩ ⟨y, h w893291, hyv⟩
      exact ⟨z, Set.mem_sUnion.mpr ⟨t₁, w877343, hzt⟩, w191316⟩

theorem w585713 {Y : Scheme.{u}} (S A : Set ↥Y) (hA : IsIrreducible A)
    (w001722 : A ⊆ S) :
    ∃ C : Set ↥Y, w127129 C S ∧ A ⊆ C := by
  have hchain : ∀ c ⊆ {C : Set ↥Y | IsIrreducible C ∧ C ⊆ S}, IsChain (· ⊆ ·) c →
      c.Nonempty → ∃ ub ∈ {C : Set ↥Y | IsIrreducible C ∧ C ⊆ S}, ∀ s ∈ c, s ⊆ ub := by
    intro c w234599 hcc w621878
    obtain ⟨t, htc⟩ := w621878
    have w713276 : (⋃₀ c).Nonempty := by
      obtain ⟨x, hx⟩ := (w234599 htc).1.1
      exact ⟨x, Set.mem_sUnion.mpr ⟨t, htc, hx⟩⟩
    refine ⟨⋃₀ c, ⟨⟨w713276, w581315 c hcc
        fun s hs => (w234599 hs).1.2⟩, Set.sUnion_subset fun s hs => (w234599 hs).2⟩,
      fun s hs => Set.subset_sUnion_of_mem hs⟩
  obtain ⟨C, hAC, hmax⟩ :=
    zorn_subset_nonempty {C : Set ↥Y | IsIrreducible C ∧ C ⊆ S} hchain A ⟨hA, w001722⟩
  have hmem : IsIrreducible C ∧ C ⊆ S := hmax.1
  refine ⟨C, ⟨hmem.1, hmem.2, ?_⟩, hAC⟩
  intro C' hC' w422697 w444808
  exact subset_antisymm (hmax.2 ⟨hC', w444808⟩ w422697) w422697

theorem w127129.w596947 {X Y : Scheme.{u}} (g : Y ⟶ X)
    (hg : GeneralizingMap (fun y : ↥Y => g y)) {S : Set ↥X} (hS : IsClosed S) {C' : Set ↥Y}
    (hC' : w127129 C' (⇑g ⁻¹' S)) {w005195 : ↥Y} (w474137 : IsGenericPoint w005195 C') :
    w127129 (closure {g w005195}) S ∧ Set.MapsTo (⇑g) C' (closure {g w005195}) := by
  have w039803 : IsIrreducible C' ∧ C' ⊆ ⇑g ⁻¹' S ∧
      ∀ D : Set ↥Y, IsIrreducible D → C' ⊆ D → D ⊆ ⇑g ⁻¹' S → D = C' := hC'
  obtain ⟨-, hsub, hmax⟩ := w039803
  have w472950 : closure ({w005195} : Set ↥Y) = C' := w474137
  have hcont : Continuous (fun y : ↥Y => g y) := g.continuous
  have w102701 : ∀ z w : ↥Y, z ∈ closure ({w} : Set ↥Y) → g z ∈ closure ({g w} : Set ↥X) := by
    intro z w hz
    have h2 : (fun y : ↥Y => g y) '' closure ({w} : Set ↥Y)
        ⊆ closure ((fun y : ↥Y => g y) '' ({w} : Set ↥Y)) :=
      image_closure_subset_closure_image hcont
    have h3 : g z ∈ closure ((fun y : ↥Y => g y) '' ({w} : Set ↥Y)) := h2 ⟨z, hz, rfl⟩
    rwa [Set.image_singleton] at h3
  have w465965 : w005195 ∈ C' := by
    rw [← w472950]
    exact subset_closure rfl
  have w044020 : g w005195 ∈ S := hsub w465965
  have w440627 : closure ({g w005195} : Set ↥X) ⊆ S :=
    hS.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr w044020)
  have w020534 : IsIrreducible (closure ({g w005195} : Set ↥X)) := isIrreducible_singleton.closure
  have hmaps : Set.MapsTo (⇑g) C' (closure ({g w005195} : Set ↥X)) := by
    intro y hy
    refine w102701 y w005195 ?_
    rw [w472950]
    exact hy
  have w471838 : IsIrreducible (closure ({g w005195} : Set ↥X)) ∧
      closure ({g w005195} : Set ↥X) ⊆ S ∧
      ∀ E : Set ↥X, IsIrreducible E → closure ({g w005195} : Set ↥X) ⊆ E → E ⊆ S →
        E = closure ({g w005195} : Set ↥X) := by
    refine ⟨w020534, w440627, ?_⟩
    intro E hE hDE w695223
    obtain ⟨η, hη⟩ := QuasiSober.sober hE.closure (isClosed_closure (s := E))
    have w239573 : closure ({η} : Set ↥X) = closure E := hη
    have w347303 : g w005195 ∈ E := hDE (subset_closure rfl)
    have w072002 : (η : ↥X) ⤳ g w005195 := by
      refine specializes_iff_mem_closure.mpr ?_
      rw [w239573]
      exact subset_closure w347303
    obtain ⟨w564961, hspec, w486733⟩ := hg w072002
    have w007996 : g w564961 = η := w486733
    have w477194 : w005195 ∈ closure ({w564961} : Set ↥Y) := specializes_iff_mem_closure.mp hspec
    have w394264 : closure E ⊆ S := hS.closure_subset_iff.mpr w695223
    have w804401 : closure ({w564961} : Set ↥Y) ⊆ ⇑g ⁻¹' S := by
      intro z hz
      have h3 : g z ∈ closure ({g w564961} : Set ↥X) := w102701 z w564961 hz
      rw [w007996, w239573] at h3
      exact w394264 h3
    have w604305 : C' ⊆ closure ({w564961} : Set ↥Y) := by
      rw [← w472950]
      exact closure_minimal (Set.singleton_subset_iff.mpr w477194) isClosed_closure
    have heq : closure ({w564961} : Set ↥Y) = C' :=
      hmax (closure ({w564961} : Set ↥Y)) isIrreducible_singleton.closure w604305 w804401
    have w062516 : w564961 ∈ C' := by
      rw [← heq]
      exact subset_closure rfl
    have w666019 : η ∈ closure ({g w005195} : Set ↥X) := by
      have h4 := hmaps w062516
      rwa [w007996] at h4
    have w118618 : closure E ⊆ closure ({g w005195} : Set ↥X) := by
      rw [← w239573]
      exact closure_minimal (Set.singleton_subset_iff.mpr w666019) isClosed_closure
    exact Set.Subset.antisymm (Set.Subset.trans subset_closure w118618) hDE
  exact ⟨w471838, hmaps⟩

theorem w938887 {X Y : Scheme.{u}} (g : Y ⟶ X)
    (hg : GeneralizingMap (fun y : ↥Y => g y)) {S : Set ↥X} (hS : IsClosed S) {C : Set ↥X}
    (hC : w127129 C S) (y : ↥Y) (hy : g y ∈ C) :
    ∃ C' : Set ↥Y, w127129 C' (⇑g ⁻¹' S) ∧ y ∈ C' ∧ Set.MapsTo (⇑g) C' C ∧
      ∀ (w005195 : ↥Y) (ξ : ↥X), IsGenericPoint w005195 C' → IsGenericPoint ξ C → g w005195 = ξ := by
  classical
  have hcont : Continuous (⇑g : ↥Y → ↥X) := g.continuous
  have w246507 : IsClosed (⇑g ⁻¹' S) := IsClosed.preimage hcont hS
  obtain ⟨ξ, hξ⟩ := w127129.w115223 hC hS
  have w420915 : closure ({ξ} : Set ↥X) = C := hξ
  obtain ⟨-, hCS, w357194⟩ := hC
  have w402071 : g y ∈ closure ({ξ} : Set ↥X) := by
    rw [w420915]; exact hy
  have hspec : ξ ⤳ g y := specializes_iff_mem_closure.mpr w402071
  obtain ⟨y₀, w943553, w001529⟩ := hg hspec
  have w215456 : g y₀ = ξ := w001529
  have w441031 : y ∈ closure ({y₀} : Set ↥Y) := specializes_iff_mem_closure.mp w943553
  have w353267 : ξ ∈ C := by
    have h0 : ξ ∈ ({ξ} : Set ↥X) := Set.mem_singleton_iff.mpr rfl
    have h1 := subset_closure h0
    rwa [w420915] at h1
  have w030411 : y₀ ∈ ⇑g ⁻¹' S := by
    have h2 : g y₀ ∈ S := by rw [w215456]; exact hCS w353267
    exact h2
  have hsub : closure ({y₀} : Set ↥Y) ⊆ ⇑g ⁻¹' S :=
    closure_minimal (Set.singleton_subset_iff.mpr w030411) w246507
  obtain ⟨C', hC', w061022⟩ :=
    w585713 (⇑g ⁻¹' S) (closure ({y₀} : Set ↥Y))
      (IsIrreducible.closure isIrreducible_singleton) hsub
  have w484948 : y₀ ∈ C' := by
    have h3 : y₀ ∈ ({y₀} : Set ↥Y) := Set.mem_singleton_iff.mpr rfl
    exact w061022 (subset_closure h3)
  have key : ∀ ζ : ↥Y, IsGenericPoint ζ C' → closure ({g ζ} : Set ↥X) = C := by
    intro ζ hζ
    obtain ⟨hcomp, -⟩ := w127129.w596947 g hg hS hC' hζ
    obtain ⟨w475199, w804401, -⟩ := hcomp
    have w093453 : closure ({ζ} : Set ↥Y) = C' := hζ
    have h4 : y₀ ∈ closure ({ζ} : Set ↥Y) := by rw [w093453]; exact w484948
    have w911673 := image_closure_subset_closure_image hcont (Set.mem_image_of_mem (⇑g) h4)
    rw [Set.image_singleton] at w911673
    rw [w215456] at w911673
    have w535141 : C ⊆ closure ({g ζ} : Set ↥X) := by
      rw [← w420915]
      exact closure_minimal (Set.singleton_subset_iff.mpr w911673) isClosed_closure
    exact w357194 (closure ({g ζ} : Set ↥X)) w475199 w535141 w804401
  obtain ⟨w183258, w856923⟩ := w127129.w115223 hC' w246507
  have w217796 : Set.MapsTo (⇑g) C' C := by
    have h7 := (w127129.w596947 g hg hS hC' w856923).2
    rwa [key w183258 w856923] at h7
  refine ⟨C', hC', w061022 w441031, w217796, ?_⟩
  intro ζ ξ₂ w093507 w258076
  have w376869 : closure ({g ζ} : Set ↥X) = C := key ζ w093507
  have w004267 : closure ({ξ₂} : Set ↥X) = C := w258076
  have hm1 : g ζ ∈ closure ({ξ₂} : Set ↥X) := by
    rw [w004267, ← w376869]
    exact subset_closure (Set.mem_singleton_iff.mpr rfl)
  have w304552 : ξ₂ ∈ closure ({g ζ} : Set ↥X) := by
    rw [w376869, ← w004267]
    exact subset_closure (Set.mem_singleton_iff.mpr rfl)
  exact ((specializes_iff_mem_closure.mpr w304552).antisymm
    (specializes_iff_mem_closure.mpr hm1)).eq

private theorem w081157 {X Y : Scheme.{u}} (W : X.IdealSheafData)
    (g : Y ⟶ X) :
    ∃ c : (W.comap g).subscheme ⟶ W.subscheme,
      IsPullback c (W.comap g).subschemeι W.subschemeι g := by
  obtain ⟨e, he⟩ : ∃ e : (W.comap g).subscheme ≅ Limits.pullback g W.subschemeι,
      e.hom ≫ Limits.pullback.fst g W.subschemeι = (W.comap g).subschemeι :=
    ⟨W.comapIso g, W.comapIso_hom_fst g⟩
  refine ⟨e.hom ≫ Limits.pullback.snd g W.subschemeι, ?_⟩
  have hsq : (W.comap g).subschemeι ≫ g
      = (e.hom ≫ Limits.pullback.snd g W.subschemeι) ≫ W.subschemeι := by
    rw [← he]
    simp only [Category.assoc, Limits.pullback.condition]
  exact (IsPullback.of_iso_pullback ⟨hsq⟩ e he rfl).flip

def w163260 {X Y : Scheme.{u}} (W : X.IdealSheafData) (g : Y ⟶ X) :
    (W.comap g).subscheme ⟶ W.subscheme :=
  (w081157 W g).choose

theorem w572117 {X Y : Scheme.{u}} (W : X.IdealSheafData) (g : Y ⟶ X) :
    IsPullback (w163260 W g) (W.comap g).subschemeι W.subschemeι g :=
  (w081157 W g).choose_spec

theorem w747113 {X Y : Scheme.{u}} (W : X.IdealSheafData) (g : Y ⟶ X) :
    w163260 W g ≫ W.subschemeι = (W.comap g).subschemeι ≫ g :=
  (w572117 W g).w

theorem w836994 (T : w933046.{u}) (_hT : T.v225906)
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g]
    (w145549 : (T.w375917 Y k' q g).v225906)
    (J : Finset (Fin T.boundary.length)) (C' : Set ↥Y)
    (hC' : C' ∈ v932612 (T.w375917 Y k' q g).boundary
      (J.image (w093709 T Y k' q g))) :
    ∃ C ∈ v932612 T.boundary J,
      Set.MapsTo (⇑g) C' C ∧
        ∀ (w005195 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint w005195 C' → IsGenericPoint ξ C → g w005195 = ξ := by
  have hg : GeneralizingMap (fun y : ↥Y => g y) :=
    AlgebraicGeometry.Flat.generalizingMap (f := g)
  have hS : IsClosed (↑(w265349 T.boundary J).support : Set ↥T.scheme) :=
    (w265349 T.boundary J).support.2
  have hcomp : w127129 C'
      (⇑g ⁻¹' (↑(w265349 T.boundary J).support : Set ↥T.scheme)) :=
    (w098705 T Y k' q g J C').mp hC'
  have hS' : IsClosed (⇑g ⁻¹' (↑(w265349 T.boundary J).support : Set ↥T.scheme)) :=
    hS.preimage g.continuous
  obtain ⟨w545084, w315680⟩ := w127129.w115223 hcomp hS'
  obtain ⟨w485066, hmaps⟩ := w127129.w596947 g hg hS hcomp w315680
  refine ⟨closure ({g w545084} : Set ↥T.scheme),
    (w050688 T.boundary J (closure ({g w545084} : Set ↥T.scheme))).mpr w485066, hmaps, ?_⟩
  intro w005195 ξ w474137 hξ
  have h1 : w005195 = w545084 := w474137.eq w315680
  have h2 : IsGenericPoint (g w545084) (closure ({g w545084} : Set ↥T.scheme)) := rfl
  rw [h1]
  exact h2.eq hξ

theorem w879052 (T : w933046.{u}) (_hT : T.v225906)
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g]
    (w145549 : (T.w375917 Y k' q g).v225906)
    (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme)
    (hC : C ∈ v932612 T.boundary J) (y : ↥Y) (hy : g y ∈ C) :
    ∃ C' ∈ v932612 (T.w375917 Y k' q g).boundary
        (J.image (w093709 T Y k' q g)),
      y ∈ C' ∧
        ∀ (w005195 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint w005195 C' → IsGenericPoint ξ C → g w005195 = ξ := by
  classical
  have hg : GeneralizingMap (fun z : ↥Y => g z) := by
    apply AlgebraicGeometry.Flat.generalizingMap
  have hS : IsClosed (↑(w265349 T.boundary J).support : Set ↥T.scheme) :=
    (w265349 T.boundary J).support.2
  have w819175 : w127129 C (↑(w265349 T.boundary J).support : Set ↥T.scheme) :=
    (w050688 T.boundary J C).mp hC
  obtain ⟨C', w987736, w895668, hmaps, hgen⟩ :=
    w938887 g hg hS w819175 y hy
  exact ⟨C', (w098705 T Y k' q g J C').mpr w987736, w895668, hgen⟩

private def w565131 {X : Scheme.{u}} (W : X.IdealSheafData) (A : Set ↥X)
    (h : IsOpen (⇑W.subschemeι ⁻¹' A)) : W.subscheme.Opens :=
  ⟨⇑W.subschemeι ⁻¹' A, h⟩

private theorem w161414 {Z₁ Z₂ Z₃ : Scheme.{u}} (a : Z₁ ⟶ Z₂)
    (b : Z₂ ⟶ Z₃) [AlgebraicGeometry.IsOpenImmersion a] [AlgebraicGeometry.IsClosedImmersion b]
    (h : TopologicalSpace.NoetherianSpace ↥Z₃) :
    AlgebraicGeometry.QuasiCompact (a ≫ b) :=
  haveI := h
  haveI : TopologicalSpace.NoetherianSpace ↥Z₁ :=
    (((AlgebraicGeometry.Scheme.Hom.isClosedEmbedding b).toIsEmbedding.toIsInducing).comp
      a.isOpenEmbedding.toIsEmbedding.toIsInducing).noetherianSpace
  ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩

private theorem w394842 {X Y : Scheme.{u}} (g : Y ⟶ X)
    [AlgebraicGeometry.Flat g]
    (W : X.IdealSheafData) (W' : Y.IdealSheafData) (hW : W' = W.comap g)
    (A : Set ↥X) (A' : Set ↥Y) (hA' : A' = ⇑g ⁻¹' A)
    (hA : IsOpen (⇑W.subschemeι ⁻¹' A))
    (hqc : AlgebraicGeometry.QuasiCompact ((w565131 W A hA).ι ≫ W.subschemeι)) :
    ∃ h' : IsOpen (⇑W'.subschemeι ⁻¹' A'),
      (Scheme.Hom.ker ((w565131 W A hA).ι ≫ W.subschemeι)).comap g =
        Scheme.Hom.ker ((w565131 W' A' h').ι ≫ W'.subschemeι) := by
  subst hW
  subst hA'
  have := hqc
  have hbase : ∀ x : ↥(W.comap g).subscheme,
      W.subschemeι (w163260 W g x) = g ((W.comap g).subschemeι x) := by
    intro x
    exact congrArg (fun m : (W.comap g).subscheme ⟶ X => m x) (w747113 W g)
  have w181343 : ⇑(W.comap g).subschemeι ⁻¹' (⇑g ⁻¹' A)
      = ⇑(w163260 W g) ⁻¹' (⇑W.subschemeι ⁻¹' A) := by
    ext x
    simp only [Set.mem_preimage]
    rw [hbase x]
  have hopen : IsOpen (⇑(W.comap g).subschemeι ⁻¹' (⇑g ⁻¹' A)) := by
    rw [w181343]
    exact hA.preimage (w163260 W g).continuous
  refine ⟨hopen, ?_⟩
  have hV : w565131 (W.comap g) (⇑g ⁻¹' A) hopen
      = w163260 W g ⁻¹ᵁ w565131 W A hA := by
    apply TopologicalSpace.Opens.ext
    exact w181343
  rw [hV]
  have w886000 := (AlgebraicGeometry.isPullback_morphismRestrict (w163260 W g)
    (w565131 W A hA)).paste_vert (w572117 W g)
  have := w836150 w886000
  exact (w900051 w886000).symm

theorem w274248 (T : w933046.{u}) (hT : T.v225906)
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g]
    (hT' : (T.w375917 Y k' q g).v225906)
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (h𝒞 : 𝒞 ⊆ v932612 T.boundary J)
    (w825371 : IsOpen (⇑(w265349 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    ∃ w704327 : IsOpen (⇑(w265349 (T.w375917 Y k' q g).boundary
            (J.image (w093709 T Y k' q g))).subschemeι ⁻¹'
          ⋃₀ {C' : Set ↥Y | C' ∈ v932612 (T.w375917 Y k' q g).boundary
              (J.image (w093709 T Y k' q g)) ∧
            ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C}),
      (w890471 T.boundary J 𝒞 w825371).comap g =
        w890471 (T.w375917 Y k' q g).boundary
          (J.image (w093709 T Y k' q g))
          {C' : Set ↥Y | C' ∈ v932612 (T.w375917 Y k' q g).boundary
              (J.image (w093709 T Y k' q g)) ∧
            ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C} w704327 := by
  classical
  have := hT.v980632
  have hns : TopologicalSpace.NoetherianSpace ↥T.scheme := inferInstance
  have w087135 : IsClosed (↑(w265349 T.boundary J).support : Set ↥T.scheme) :=
    (w265349 T.boundary J).support.2
  have w083576 : IsClosed (⇑g ⁻¹' (↑(w265349 T.boundary J).support : Set ↥T.scheme)) :=
    w087135.preimage g.continuous
  have hU : (⋃₀ {C' : Set ↥Y | C' ∈ v932612 (T.w375917 Y k' q g).boundary
        (J.image (w093709 T Y k' q g)) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C})
      = ⇑g ⁻¹' ⋃₀ 𝒞 := by
    ext y
    simp only [Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨C', ⟨-, C, w392572, hmaps⟩, w895668⟩
      exact ⟨C, w392572, hmaps w895668⟩
    · rintro ⟨C, w392572, w567796⟩
      obtain ⟨C', w168099, w895668, hgen⟩ :=
        w879052 T hT Y k' q g hT' J C (h𝒞 w392572) y w567796
      obtain ⟨C₀, w276361, w863764, w485161⟩ :=
        w836994 T hT Y k' q g hT' J C' w168099
      obtain ⟨w005195, w474137⟩ := w127129.w115223
        ((w098705 T Y k' q g J C').mp w168099) w083576
      obtain ⟨ξ, hξ⟩ := w127129.w115223
        ((w050688 T.boundary J C).mp (h𝒞 w392572)) w087135
      obtain ⟨w545084, w315680⟩ := w127129.w115223
        ((w050688 T.boundary J C₀).mp w276361) w087135
      have h1 : g w005195 = ξ := hgen w005195 ξ w474137 hξ
      have h2 : g w005195 = w545084 := w485161 w005195 w545084 w474137 w315680
      have w901032 : closure ({ξ} : Set ↥T.scheme) = C := hξ
      have w139150 : closure ({w545084} : Set ↥T.scheme) = C₀ := w315680
      have h3 : C₀ = C := by rw [← w139150, ← w901032, ← h1, ← h2]
      refine ⟨C', ⟨w168099, C, w392572, ?_⟩, w895668⟩
      rw [← h3]
      exact w863764
  have hqc := w161414
    (w565131 (w265349 T.boundary J) (⋃₀ 𝒞) w825371).ι
    (w265349 T.boundary J).subschemeι hns
  obtain ⟨h', w441061⟩ := w394842 g (w265349 T.boundary J)
    (w265349 (T.w375917 Y k' q g).boundary (J.image (w093709 T Y k' q g)))
    (w308467 T Y k' q g J) (⋃₀ 𝒞)
    (⋃₀ {C' : Set ↥Y | C' ∈ v932612 (T.w375917 Y k' q g).boundary
        (J.image (w093709 T Y k' q g)) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C})
    hU w825371 hqc
  exact ⟨h', w441061⟩

def w897784 (T : w933046.{u}) : Prop :=
  ∀ x ∈ w185976 T.ideal T.mult, ∃ U : T.scheme.Opens, x ∈ U ∧
    ∃ a : Fin T.boundary.length → ℕ,
      T.ideal.comap U.ι =
        (List.ofFn fun i => (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤

theorem w570747 (T : w933046.{u}) :
    w897784 T ↔
      ∀ x ∈ w185976 T.ideal T.mult, ∃ U : T.scheme.Opens, x ∈ U ∧
        ∃ a : Fin T.boundary.length → ℕ,
          T.ideal.comap U.ι =
            (List.ofFn fun i => (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤ :=
  Iff.rfl

end w947660

end
