import Mathlib
import R.M92452
import R.M17303
import R.M25534
import R.M98547
import R.M43716
import R.M12810
import R.M37177
import R.M20159
import R.M31313
import R.M80076
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

theorem w917698
    {X : Type*} [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X]
    {V : Set X} (hV : Dense V) {C : Set X} (hC : C ∈ irreducibleComponents X) :
    (C ∩ V).Nonempty := by
  classical
  have hfin : (irreducibleComponents X).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have w539228 : (irreducibleComponents X \ {C}).Finite := hfin.subset (fun _ h => h.1)
  have w714616 : IsIrreducible C := hC.1
  have w558857 : IsClosed (⋃₀ (irreducibleComponents X \ {C})) := by
    rw [Set.sUnion_eq_biUnion]
    exact w539228.isClosed_biUnion fun C' hC' => isClosed_of_mem_irreducibleComponents _ hC'.1
  have w231994 : ¬ C ⊆ ⋃₀ (irreducibleComponents X \ {C}) := by
    intro hsub
    have w117265 : C ⊆ ⋃₀ (↑w539228.toFinset : Set (Set X)) := by
      rwa [Set.Finite.coe_toFinset]
    obtain ⟨z, hz, w543904⟩ := isIrreducible_iff_sUnion_isClosed.mp w714616 w539228.toFinset
      (fun z hz => isClosed_of_mem_irreducibleComponents _ (w539228.mem_toFinset.mp hz).1) w117265
    have hz' : z ∈ irreducibleComponents X \ {C} := w539228.mem_toFinset.mp hz
    have w984896 : IsIrreducible z := hz'.1.1
    have hzC : z ⊆ C := hC.2 w984896 w543904
    exact hz'.2 (Set.mem_singleton_iff.mpr (Set.Subset.antisymm hzC w543904))
  obtain ⟨x, hxC, hxF⟩ := Set.not_subset.mp w231994
  have w455757 : (⋃₀ (irreducibleComponents X \ {C}))ᶜ ⊆ C := by
    intro y hy
    by_contra w567796
    have w713276 : irreducibleComponent y ≠ C := by
      intro h
      apply w567796
      rw [← h]
      exact mem_irreducibleComponent
    have hmem : irreducibleComponent y ∈ irreducibleComponents X \ {C} :=
      ⟨irreducibleComponent_mem_irreducibleComponents y,
        fun hmm => w713276 (Set.mem_singleton_iff.mp hmm)⟩
    exact hy (Set.mem_sUnion.mpr ⟨irreducibleComponent y, hmem, mem_irreducibleComponent⟩)
  obtain ⟨y, hyU, hyV⟩ := mem_closure_iff.mp (hV x) _ w558857.isOpen_compl hxF
  exact ⟨y, w455757 hyU, hyV⟩

namespace w534533

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]

variable (S : w534533 k Y w864074)

theorem w654728 (i : ℕ) :
    Topology.IsClosedEmbedding ⇑(S.w440371 i).base := by
  have hrange : Set.range ⇑(S.w440371 i).base
      = ((S.w673570 i).support : Set ↥(S.v538031 i)) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι ..
  refine ⟨(S.w440371 i).isEmbedding, ?_⟩
  rw [hrange]
  exact (S.w673570 i).support.2

theorem w416817
    (hN : ∀ j ≤ S.v725453, AlgebraicGeometry.IsNoetherian (S.v538031 j)) (i : ℕ) (hi : i ≤ S.v725453) :
    TopologicalSpace.NoetherianSpace ↥(S.w917469 i) := by
  have := hN i hi
  exact S.w619952 i inferInstance

theorem w425429 (i : ℕ) (C : Set ↥(S.w917469 i))
    (hC : C ∈ irreducibleComponents ↥(S.w917469 i)) (hfr : C ∉ S.w480388 i)
    (η : ↥(S.w917469 i)) (hη : IsGenericPoint η C) :
    (S.w440371 i).base η ∉ ((S.w558126 i).support : Set ↥(S.v538031 i)) := by
  intro hmem
  have w341945 : closure ({η} : Set ↥(S.w917469 i)) = C := hη
  have hclosed : IsClosed
      (⇑(S.w440371 i).base ⁻¹' ((S.w558126 i).support : Set ↥(S.v538031 i))) :=
    IsClosed.preimage (S.w440371 i).base.hom.continuous ((S.w558126 i).support).2
  have w455385 : η ∈ ⇑(S.w440371 i).base ⁻¹' ((S.w558126 i).support : Set ↥(S.v538031 i)) :=
    hmem
  have hsub : C ⊆ ⇑(S.w440371 i).base ⁻¹' ((S.w558126 i).support : Set ↥(S.v538031 i)) := by
    rw [← w341945]
    exact hclosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr w455385)
  exact hfr ((S.w920117 i C).mpr ⟨hC, Set.image_subset_iff.mpr hsub⟩)

theorem w664254 [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.v725453, AlgebraicGeometry.IsNoetherian (S.v538031 j)) (i : ℕ) (hi : i < S.v725453) :
    Set.range ⇑(S.w440371 (i + 1)).base =
      closure (⇑(S.w034668 i).base ⁻¹'
        (((S.w673570 i).support : Set ↥(S.v538031 i)) \
          ((S.w558126 i).support : Set ↥(S.v538031 i)))) := by
  have w451192 : AlgebraicGeometry.IsNoetherian (S.v538031 (i + 1)) := hN (i + 1) hi
  have hns : TopologicalSpace.NoetherianSpace ↥(S.v538031 (i + 1)) := inferInstance
  have hqc := S.w579744 i hns
  have h1 : Set.range ⇑(S.w440371 (i + 1)).base
      = ((S.w673570 (i + 1)).support : Set ↥(S.v538031 (i + 1))) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι ..
  rw [h1]
  exact w805578 (S.w034668 i) (S.w558126 i) (S.w673570 i)

abbrev w469396 (i : ℕ) : (S.v538031 i).Opens := (S.w558126 i).support.compl

@[simp] theorem w806908 (i : ℕ) (x : ↥(S.v538031 i)) :
    x ∈ S.w469396 i ↔ x ∉ ((S.w558126 i).support : Set ↥(S.v538031 i)) := Iff.rfl

theorem w321736 (i : ℕ) (hi : i < S.v725453) :
    CategoryTheory.IsIso (S.w034668 i ∣_ S.w469396 i) := by
  have h : w718279 (S.w034668 i) (S.w558126 i) :=
    S.w481659.w836267 i hi
  have h1 := h.v243971 (S.w558126 i).support.compl
  rw [w350967 (S.w558126 i)] at h1
  exact h1.w468931

def w429830 (i : ℕ) : (S.w917469 i).Opens :=
  (TopologicalSpace.Opens.map (S.w440371 i).base).obj (S.w469396 i)

@[simp] theorem w476732 (i : ℕ) (x : ↥(S.w917469 i)) :
    x ∈ S.w429830 i ↔
      (S.w440371 i).base x ∉ ((S.w558126 i).support : Set ↥(S.v538031 i)) := Iff.rfl

theorem w609732 [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.v725453, AlgebraicGeometry.IsNoetherian (S.v538031 j)) (i : ℕ) (hi : i < S.v725453)
    (x : ↥(S.w917469 (i + 1)))
    (hx : (S.w440371 i).base ((S.w630109 i).base x) ∉
      ((S.w558126 i).support : Set ↥(S.v538031 i)))
    (ξ : ↥(S.w917469 i)) (hξ : ξ ⤳ (S.w630109 i).base x) :
    ∃ z : ↥(S.w917469 (i + 1)), z ⤳ x ∧ (S.w630109 i).base z = ξ := by
  classical
  have w056626 : CategoryTheory.IsIso (S.w034668 i ∣_ S.w469396 i) :=
    S.w321736 i hi
  have w555952 : Continuous ⇑(S.w440371 i).base := (S.w440371 i).base.hom.continuous
  have w043330 : Continuous ⇑(Scheme.Opens.ι (S.w034668 i ⁻¹ᵁ S.w469396 i)).base :=
    (Scheme.Opens.ι (S.w034668 i ⁻¹ᵁ S.w469396 i)).base.hom.continuous
  have w751700 : Continuous ⇑(CategoryTheory.inv (S.w034668 i ∣_ S.w469396 i)).base :=
    (CategoryTheory.inv (S.w034668 i ∣_ S.w469396 i)).base.hom.continuous
  have hcomm : ∀ w : ↥(S.w917469 (i + 1)),
      (S.w440371 i).base ((S.w630109 i).base w)
        = (S.w034668 i).base ((S.w440371 (i + 1)).base w) := by
    intro w
    have h2 : (S.w630109 i ≫ S.w440371 i).base w
        = (S.w440371 (i + 1) ≫ S.w034668 i).base w := by
      rw [S.w744473 i]
    exact h2
  have w555574 : Set.range ⇑(S.w440371 i).base
      = ((S.w673570 i).support : Set ↥(S.v538031 i)) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι ..
  have w372377 : Set.range ⇑(S.w440371 (i + 1)).base
      = closure (⇑(S.w034668 i).base ⁻¹'
        (((S.w673570 i).support : Set ↥(S.v538031 i)) \
          ((S.w558126 i).support : Set ↥(S.v538031 i)))) :=
    S.w664254 hN i hi
  have w615197 : Topology.IsClosedEmbedding ⇑(S.w440371 (i + 1)).base :=
    S.w654728 (i + 1)
  have w501192 : Topology.IsClosedEmbedding ⇑(S.w440371 i).base := S.w654728 i
  have w204459 : Set.range ⇑(Scheme.Opens.ι (S.w469396 i)).base
      = ((S.w469396 i : (S.v538031 i).Opens) : Set ↥(S.v538031 i)) := by
    rw [Scheme.Opens.range_ι]
  have w522360 : Set.range ⇑(Scheme.Opens.ι (S.w034668 i ⁻¹ᵁ S.w469396 i)).base
      = ((S.w034668 i ⁻¹ᵁ S.w469396 i : (S.v538031 (i + 1)).Opens) :
          Set ↥(S.v538031 (i + 1))) := by
    rw [Scheme.Opens.range_ι]
  have w337739 : Function.Injective ⇑(Scheme.Opens.ι (S.w469396 i)).base :=
    (Scheme.Opens.ι (S.w469396 i)).isEmbedding.injective
  have w232919 : IsOpenMap ⇑(Scheme.Opens.ι (S.w469396 i)).base := by
    refine (Scheme.Opens.ι (S.w469396 i)).isEmbedding.toIsInducing.isOpenMap ?_
    rw [w204459]
    exact (S.w469396 i).2
  have w837231 : ∀ w : ↥((S.w034668 i ⁻¹ᵁ S.w469396 i).toScheme),
      (Scheme.Opens.ι (S.w469396 i)).base
          ((S.w034668 i ∣_ S.w469396 i).base w)
        = (S.w034668 i).base
          ((Scheme.Opens.ι (S.w034668 i ⁻¹ᵁ S.w469396 i)).base w) := by
    intro w
    have h2 : ((S.w034668 i ∣_ S.w469396 i) ≫
          Scheme.Opens.ι (S.w469396 i)).base w
        = (Scheme.Opens.ι (S.w034668 i ⁻¹ᵁ S.w469396 i) ≫ S.w034668 i).base w := by
      rw [morphismRestrict_ι]
    exact h2
  have w901235 : ∀ y : ↥((S.w469396 i).toScheme),
      (S.w034668 i ∣_ S.w469396 i).base
          ((CategoryTheory.inv (S.w034668 i ∣_ S.w469396 i)).base y) = y := by
    intro y
    have h2 : (CategoryTheory.inv (S.w034668 i ∣_ S.w469396 i) ≫
        (S.w034668 i ∣_ S.w469396 i)).base y = y := by
      rw [CategoryTheory.IsIso.inv_hom_id]
      simp
    exact h2
  have w521356 : ∀ w : ↥((S.w034668 i ⁻¹ᵁ S.w469396 i).toScheme),
      (CategoryTheory.inv (S.w034668 i ∣_ S.w469396 i)).base
          ((S.w034668 i ∣_ S.w469396 i).base w) = w := by
    intro w
    have h2 : ((S.w034668 i ∣_ S.w469396 i) ≫
        CategoryTheory.inv (S.w034668 i ∣_ S.w469396 i)).base w = w := by
      rw [CategoryTheory.IsIso.hom_inv_id]
      simp
    exact h2
  have hK1 : ∀ c : ↥(S.v538031 i),
      c ∉ ((S.w558126 i).support : Set ↥(S.v538031 i)) →
      ∃ c' : ↥(S.v538031 (i + 1)), (S.w034668 i).base c' = c := by
    intro c hc
    have hcU : c ∈ Set.range ⇑(Scheme.Opens.ι (S.w469396 i)).base := by
      rw [w204459]
      exact hc
    obtain ⟨y, hy⟩ := hcU
    refine ⟨(Scheme.Opens.ι (S.w034668 i ⁻¹ᵁ S.w469396 i)).base
      ((CategoryTheory.inv (S.w034668 i ∣_ S.w469396 i)).base y), ?_⟩
    rw [← w837231, w901235, hy]
  have hK2 : ∀ c' e' : ↥(S.v538031 (i + 1)),
      (S.w034668 i).base c' ∉ ((S.w558126 i).support : Set ↥(S.v538031 i)) →
      (S.w034668 i).base e' ∉ ((S.w558126 i).support : Set ↥(S.v538031 i)) →
      (S.w034668 i).base e'
          ∈ closure ({(S.w034668 i).base c'} : Set ↥(S.v538031 i)) →
      e' ∈ closure ({c'} : Set ↥(S.v538031 (i + 1))) := by
    intro c' e' hc' w681963 w217862
    have w120835 : c' ∈ Set.range ⇑(Scheme.Opens.ι (S.w034668 i ⁻¹ᵁ S.w469396 i)).base := by
      rw [w522360]
      exact hc'
    have he'' : e' ∈ Set.range ⇑(Scheme.Opens.ι (S.w034668 i ⁻¹ᵁ S.w469396 i)).base := by
      rw [w522360]
      exact w681963
    obtain ⟨w₁, hw₁⟩ := w120835
    obtain ⟨w₂, hw₂⟩ := he''
    have w194475 : (Scheme.Opens.ι (S.w469396 i)).base
          ((S.w034668 i ∣_ S.w469396 i).base w₂)
        ∈ closure ({(Scheme.Opens.ι (S.w469396 i)).base
          ((S.w034668 i ∣_ S.w469396 i).base w₁)} : Set ↥(S.v538031 i)) := by
      rw [w837231 w₂, w837231 w₁, hw₁, hw₂]
      exact w217862
    have w408537 := IsOpenMap.w547384 w232919 w337739 w194475
    have w333812 := specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr w408537).map w751700)
    rw [w521356 w₂, w521356 w₁] at w333812
    have w921818 := specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr w333812).map w043330)
    rw [hw₁, hw₂] at w921818
    exact w921818
  have w551736 : (S.w630109 i).base x ∈ closure ({ξ} : Set ↥(S.w917469 i)) :=
    specializes_iff_mem_closure.mp hξ
  have h1 : (S.w440371 i).base ((S.w630109 i).base x)
      ∈ closure ({(S.w440371 i).base ξ} : Set ↥(S.v538031 i)) :=
    specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr w551736).map w555952)
  have w348388 : (S.w440371 i).base ξ ∉ ((S.w558126 i).support : Set ↥(S.v538031 i)) := by
    obtain ⟨t, htc, w082701⟩ := (mem_closure_iff.mp h1)
      (((S.w558126 i).support : Set ↥(S.v538031 i))ᶜ)
      ((S.w558126 i).support.2).isOpen_compl hx
    rw [Set.mem_singleton_iff] at w082701
    rwa [w082701] at htc
  obtain ⟨c', hc'⟩ := hK1 ((S.w440371 i).base ξ) w348388
  have w210726 : c' ∈ ⇑(S.w034668 i).base ⁻¹'
      (((S.w673570 i).support : Set ↥(S.v538031 i)) \
        ((S.w558126 i).support : Set ↥(S.v538031 i))) := by
    have h5 : (S.w034668 i).base c' ∈ (((S.w673570 i).support : Set ↥(S.v538031 i)) \
        ((S.w558126 i).support : Set ↥(S.v538031 i))) := by
      rw [hc']
      refine ⟨?_, w348388⟩
      rw [← w555574]
      exact Set.mem_range_self ξ
    exact h5
  have w680602 : c' ∈ Set.range ⇑(S.w440371 (i + 1)).base := by
    rw [w372377]
    exact subset_closure w210726
  obtain ⟨z, hz⟩ := w680602
  have hfz : (S.w630109 i).base z = ξ := by
    apply w501192.injective
    rw [hcomm z, hz, hc']
  refine ⟨z, ?_, hfz⟩
  have hspec : (S.w034668 i).base ((S.w440371 (i + 1)).base x)
      ∈ closure ({(S.w034668 i).base c'} : Set ↥(S.v538031 i)) := by
    rw [hc', ← hcomm x]
    exact h1
  have w424931 := hK2 c' ((S.w440371 (i + 1)).base x) (by rw [hc']; exact w348388)
    (by rw [← hcomm x]; exact hx) hspec
  rw [← hz] at w424931
  exact w615197.isInducing.specializes_iff.mp (specializes_iff_mem_closure.mpr w424931)

abbrev w339962 (i : ℕ) : (S.w917469 (i + 1)).Opens :=
  (TopologicalSpace.Opens.map (S.w630109 i).base).obj (S.w429830 i)

theorem w888986 (i : ℕ) (x : ↥(S.w917469 (i + 1))) :
    x ∈ S.w339962 i ↔
      (S.w440371 i).base ((S.w630109 i).base x) ∉
        ((S.w558126 i).support : Set ↥(S.v538031 i)) := Iff.rfl

theorem w478564 [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.v725453, AlgebraicGeometry.IsNoetherian (S.v538031 j)) (i : ℕ) (hi : i < S.v725453)
    (C : Set ↥(S.w917469 (i + 1))) (hC : C ∈ irreducibleComponents ↥(S.w917469 (i + 1)))
    (η : ↥(S.w917469 (i + 1))) (hη : IsGenericPoint η C) :
    ∃ C' : Set ↥(S.w917469 i), C' ∈ irreducibleComponents ↥(S.w917469 i) ∧
      IsGenericPoint ((S.w630109 i).base η) C' ∧ C' ∉ S.w480388 i := by
  classical
  have w796206 : TopologicalSpace.NoetherianSpace ↥(S.w917469 (i + 1)) :=
    S.w416817 hN (i + 1) hi
  have w056626 : CategoryTheory.IsIso (S.w034668 i ∣_ S.w469396 i) :=
    S.w321736 i hi
  have w555952 : Continuous ⇑(S.w440371 i).base := (S.w440371 i).base.hom.continuous
  have w565419 : Continuous ⇑(S.w630109 i).base := (S.w630109 i).base.hom.continuous
  have w043330 : Continuous ⇑(Scheme.Opens.ι (S.w034668 i ⁻¹ᵁ S.w469396 i)).base :=
    (Scheme.Opens.ι (S.w034668 i ⁻¹ᵁ S.w469396 i)).base.hom.continuous
  have w751700 : Continuous ⇑(CategoryTheory.inv (S.w034668 i ∣_ S.w469396 i)).base :=
    (CategoryTheory.inv (S.w034668 i ∣_ S.w469396 i)).base.hom.continuous
  have hcomm : ∀ x : ↥(S.w917469 (i + 1)),
      (S.w440371 i).base ((S.w630109 i).base x)
        = (S.w034668 i).base ((S.w440371 (i + 1)).base x) := by
    intro x
    have h2 : (S.w630109 i ≫ S.w440371 i).base x
        = (S.w440371 (i + 1) ≫ S.w034668 i).base x := by
      rw [S.w744473 i]
    exact h2
  have w555574 : Set.range ⇑(S.w440371 i).base
      = ((S.w673570 i).support : Set ↥(S.v538031 i)) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι ..
  have w372377 : Set.range ⇑(S.w440371 (i + 1)).base
      = closure (⇑(S.w034668 i).base ⁻¹'
        (((S.w673570 i).support : Set ↥(S.v538031 i)) \
          ((S.w558126 i).support : Set ↥(S.v538031 i)))) :=
    S.w664254 hN i hi
  have w615197 : Topology.IsClosedEmbedding ⇑(S.w440371 (i + 1)).base :=
    S.w654728 (i + 1)
  have w501192 : Topology.IsClosedEmbedding ⇑(S.w440371 i).base := S.w654728 i
  have w204459 : Set.range ⇑(Scheme.Opens.ι (S.w469396 i)).base
      = ((S.w469396 i : (S.v538031 i).Opens) : Set ↥(S.v538031 i)) := by
    rw [Scheme.Opens.range_ι]
  have w522360 : Set.range ⇑(Scheme.Opens.ι (S.w034668 i ⁻¹ᵁ S.w469396 i)).base
      = ((S.w034668 i ⁻¹ᵁ S.w469396 i : (S.v538031 (i + 1)).Opens) :
          Set ↥(S.v538031 (i + 1))) := by
    rw [Scheme.Opens.range_ι]
  have w337739 : Function.Injective ⇑(Scheme.Opens.ι (S.w469396 i)).base :=
    (Scheme.Opens.ι (S.w469396 i)).isEmbedding.injective
  have w232919 : IsOpenMap ⇑(Scheme.Opens.ι (S.w469396 i)).base := by
    refine (Scheme.Opens.ι (S.w469396 i)).isEmbedding.toIsInducing.isOpenMap ?_
    rw [w204459]
    exact (S.w469396 i).2
  have w837231 : ∀ x : ↥((S.w034668 i ⁻¹ᵁ S.w469396 i).toScheme),
      (Scheme.Opens.ι (S.w469396 i)).base
          ((S.w034668 i ∣_ S.w469396 i).base x)
        = (S.w034668 i).base
          ((Scheme.Opens.ι (S.w034668 i ⁻¹ᵁ S.w469396 i)).base x) := by
    intro x
    have h2 : ((S.w034668 i ∣_ S.w469396 i) ≫
          Scheme.Opens.ι (S.w469396 i)).base x
        = (Scheme.Opens.ι (S.w034668 i ⁻¹ᵁ S.w469396 i) ≫ S.w034668 i).base x := by
      rw [morphismRestrict_ι]
    exact h2
  have w901235 : ∀ y : ↥((S.w469396 i).toScheme),
      (S.w034668 i ∣_ S.w469396 i).base
          ((CategoryTheory.inv (S.w034668 i ∣_ S.w469396 i)).base y) = y := by
    intro y
    have h2 : (CategoryTheory.inv (S.w034668 i ∣_ S.w469396 i) ≫
        (S.w034668 i ∣_ S.w469396 i)).base y = y := by
      rw [CategoryTheory.IsIso.inv_hom_id]
      simp
    exact h2
  have w521356 : ∀ x : ↥((S.w034668 i ⁻¹ᵁ S.w469396 i).toScheme),
      (CategoryTheory.inv (S.w034668 i ∣_ S.w469396 i)).base
          ((S.w034668 i ∣_ S.w469396 i).base x) = x := by
    intro x
    have h2 : ((S.w034668 i ∣_ S.w469396 i) ≫
        CategoryTheory.inv (S.w034668 i ∣_ S.w469396 i)).base x = x := by
      rw [CategoryTheory.IsIso.hom_inv_id]
      simp
    exact h2
  have hK1 : ∀ c : ↥(S.v538031 i),
      c ∉ ((S.w558126 i).support : Set ↥(S.v538031 i)) →
      ∃ c' : ↥(S.v538031 (i + 1)), (S.w034668 i).base c' = c := by
    intro c hc
    have hcU : c ∈ Set.range ⇑(Scheme.Opens.ι (S.w469396 i)).base := by
      rw [w204459]
      exact hc
    obtain ⟨y, hy⟩ := hcU
    refine ⟨(Scheme.Opens.ι (S.w034668 i ⁻¹ᵁ S.w469396 i)).base
      ((CategoryTheory.inv (S.w034668 i ∣_ S.w469396 i)).base y), ?_⟩
    rw [← w837231, w901235, hy]
  have hK2 : ∀ c' e' : ↥(S.v538031 (i + 1)),
      (S.w034668 i).base c' ∉ ((S.w558126 i).support : Set ↥(S.v538031 i)) →
      (S.w034668 i).base e' ∉ ((S.w558126 i).support : Set ↥(S.v538031 i)) →
      (S.w034668 i).base e'
          ∈ closure ({(S.w034668 i).base c'} : Set ↥(S.v538031 i)) →
      e' ∈ closure ({c'} : Set ↥(S.v538031 (i + 1))) := by
    intro c' e' hc' w681963 w217862
    have w120835 : c' ∈ Set.range ⇑(Scheme.Opens.ι (S.w034668 i ⁻¹ᵁ S.w469396 i)).base := by
      rw [w522360]
      exact hc'
    have he'' : e' ∈ Set.range ⇑(Scheme.Opens.ι (S.w034668 i ⁻¹ᵁ S.w469396 i)).base := by
      rw [w522360]
      exact w681963
    obtain ⟨x, hx⟩ := w120835
    obtain ⟨w, hw⟩ := he''
    have w194475 : (Scheme.Opens.ι (S.w469396 i)).base
          ((S.w034668 i ∣_ S.w469396 i).base w)
        ∈ closure ({(Scheme.Opens.ι (S.w469396 i)).base
          ((S.w034668 i ∣_ S.w469396 i).base x)} : Set ↥(S.v538031 i)) := by
      rw [w837231 w, w837231 x, hx, hw]
      exact w217862
    have w408537 := IsOpenMap.w547384 w232919 w337739 w194475
    have w333812 := specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr w408537).map w751700)
    rw [w521356 w, w521356 x] at w333812
    have w921818 := specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr w333812).map w043330)
    rw [hx, hw] at w921818
    exact w921818
  have w598214 : (⇑(S.w034668 i).base ⁻¹'
        (((S.w673570 i).support : Set ↥(S.v538031 i)) \
          ((S.w558126 i).support : Set ↥(S.v538031 i))))
      ⊆ ⇑(S.w440371 (i + 1)).base ''
        (↑(S.w339962 i) : Set ↥(S.w917469 (i + 1))) := by
    intro w hw
    have hwr : w ∈ Set.range ⇑(S.w440371 (i + 1)).base := by
      rw [w372377]
      exact subset_closure hw
    obtain ⟨a, ha⟩ := hwr
    refine ⟨a, ?_, ha⟩
    refine (S.w888986 i a).mpr ?_
    rw [hcomm a, ha]
    exact hw.2
  have w998048 : Dense (↑(S.w339962 i) : Set ↥(S.w917469 (i + 1))) := by
    intro x
    have h2 := closure_mono w598214
    rw [← w372377] at h2
    have h3 := h2 (Set.mem_range_self x)
    rw [w615197.closure_image_eq] at h3
    obtain ⟨y, hy, hyx⟩ := h3
    rwa [w615197.injective hyx] at hy
  have w010039 : (S.w440371 i).base ((S.w630109 i).base η)
      ∉ ((S.w558126 i).support : Set ↥(S.v538031 i)) := by
    obtain ⟨y, w567796, hyV⟩ :=
      w917698 w998048 hC
    have hyc : y ∈ closure ({η} : Set ↥(S.w917469 (i + 1))) := by
      rw [hη]
      exact w567796
    obtain ⟨z, hzV, w076573⟩ :=
      (mem_closure_iff.mp hyc) (↑(S.w339962 i) : Set ↥(S.w917469 (i + 1)))
        (S.w339962 i).2 hyV
    rw [Set.mem_singleton_iff] at w076573
    rw [w076573] at hzV
    exact (S.w888986 i η).mp hzV
  have w588374 : ∀ ξ : ↥(S.w917469 i),
      (S.w630109 i).base η ∈ closure ({ξ} : Set ↥(S.w917469 i)) →
      ∃ z : ↥(S.w917469 (i + 1)), (S.w630109 i).base z = ξ ∧
        η ∈ closure ({z} : Set ↥(S.w917469 (i + 1))) := by
    intro ξ hmem
    have h1 : (S.w440371 i).base ((S.w630109 i).base η)
        ∈ closure ({(S.w440371 i).base ξ} : Set ↥(S.v538031 i)) :=
      specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr hmem).map w555952)
    have w348388 : (S.w440371 i).base ξ ∉ ((S.w558126 i).support : Set ↥(S.v538031 i)) := by
      obtain ⟨t, htc, w082701⟩ := (mem_closure_iff.mp h1)
        (((S.w558126 i).support : Set ↥(S.v538031 i))ᶜ)
        ((S.w558126 i).support.2).isOpen_compl w010039
      rw [Set.mem_singleton_iff] at w082701
      rwa [w082701] at htc
    obtain ⟨c', hc'⟩ := hK1 ((S.w440371 i).base ξ) w348388
    have w210726 : c' ∈ ⇑(S.w034668 i).base ⁻¹'
        (((S.w673570 i).support : Set ↥(S.v538031 i)) \
          ((S.w558126 i).support : Set ↥(S.v538031 i))) := by
      have h5 : (S.w034668 i).base c' ∈ (((S.w673570 i).support : Set ↥(S.v538031 i)) \
          ((S.w558126 i).support : Set ↥(S.v538031 i))) := by
        rw [hc']
        refine ⟨?_, w348388⟩
        rw [← w555574]
        exact Set.mem_range_self ξ
      exact h5
    have w680602 : c' ∈ Set.range ⇑(S.w440371 (i + 1)).base := by
      rw [w372377]
      exact subset_closure w210726
    obtain ⟨z, hz⟩ := w680602
    have hfz : (S.w630109 i).base z = ξ := by
      apply w501192.injective
      rw [hcomm z, hz, hc']
    refine ⟨z, hfz, ?_⟩
    have hspec : (S.w034668 i).base ((S.w440371 (i + 1)).base η)
        ∈ closure ({(S.w034668 i).base c'} : Set ↥(S.v538031 i)) := by
      rw [hc', ← hcomm η]
      exact h1
    have w424931 := hK2 c' ((S.w440371 (i + 1)).base η) (by rw [hc']; exact w348388)
      (by rw [← hcomm η]; exact w010039) hspec
    rw [← hz] at w424931
    exact specializes_iff_mem_closure.mp
      (w615197.isInducing.specializes_iff.mp (specializes_iff_mem_closure.mpr w424931))
  have w989759 : closure ({(S.w630109 i).base η} : Set ↥(S.w917469 i))
      ∈ irreducibleComponents ↥(S.w917469 i) := by
    refine ⟨isIrreducible_singleton.closure, ?_⟩
    intro D hD hsub
    obtain ⟨ξ, hξ⟩ := QuasiSober.sober hD.closure isClosed_closure
    have w218222 : (S.w630109 i).base η ∈ closure ({ξ} : Set ↥(S.w917469 i)) := by
      rw [hξ]
      exact subset_closure (hsub (subset_closure rfl))
    obtain ⟨z, hfz, w741803⟩ := w588374 ξ w218222
    have w543904 : C ⊆ closure ({z} : Set ↥(S.w917469 (i + 1))) := by
      rw [← hη]
      exact closure_minimal (Set.singleton_subset_iff.mpr w741803) isClosed_closure
    have hzC : closure ({z} : Set ↥(S.w917469 (i + 1))) ⊆ C :=
      hC.2 isIrreducible_singleton.closure w543904
    have w076573 : z ∈ closure ({η} : Set ↥(S.w917469 (i + 1))) := by
      rw [hη]
      exact hzC (subset_closure rfl)
    have w276298 : ξ ∈ closure ({(S.w630109 i).base η} : Set ↥(S.w917469 i)) := by
      have w428092 := specializes_iff_mem_closure.mp
        ((specializes_iff_mem_closure.mpr w076573).map w565419)
      rwa [hfz] at w428092
    intro d hd
    have hd' : d ∈ closure ({ξ} : Set ↥(S.w917469 i)) := by
      rw [hξ]
      exact subset_closure hd
    exact closure_minimal (Set.singleton_subset_iff.mpr w276298) isClosed_closure hd'
  have w326417 : closure ({(S.w630109 i).base η} : Set ↥(S.w917469 i))
      ∉ S.w480388 i := by
    intro hfr
    have h2 := ((S.w920117 i _).mp hfr).2
    exact w010039 (h2 ⟨(S.w630109 i).base η, subset_closure rfl, rfl⟩)
  exact ⟨closure ({(S.w630109 i).base η} : Set ↥(S.w917469 i)), w989759, rfl, w326417⟩

def w530655 (j : ℕ) : (n : ℕ) → (S.v538031 (j + n) ⟶ S.v538031 j)
  | 0 => 𝟙 _
  | (n + 1) => S.w034668 (j + n) ≫ w530655 j n

@[simp] theorem w885867 (j : ℕ) : S.w530655 j 0 = 𝟙 _ := rfl

@[simp] theorem w493480 (j n : ℕ) :
    S.w530655 j (n + 1) = S.w034668 (j + n) ≫ S.w530655 j n := rfl

def w248063 (j : ℕ) : (n : ℕ) → (S.w917469 (j + n + 1) ⟶ S.w917469 j)
  | 0 => S.w630109 j
  | (n + 1) => S.w630109 (j + n + 1) ≫ w248063 j n

@[simp] theorem w436013 (j : ℕ) : S.w248063 j 0 = S.w630109 j := rfl

@[simp] theorem w398312 (j n : ℕ) :
    S.w248063 j (n + 1) = S.w630109 (j + n + 1) ≫ S.w248063 j n := rfl

private def w844429 (i j : ℕ) (f : S.v538031 i ⟶ S.v538031 j) : Prop :=
  ∀ C ∈ irreducibleComponents ↥(S.w917469 i), C ∉ S.w480388 i →
    ∀ η : ↥(S.w917469 i), IsGenericPoint η C →
      f.base ((S.w440371 i).base η) ∉ ((S.w558126 j).support : Set ↥(S.v538031 j))

private def w876509 (i j : ℕ) (f : S.v538031 i ⟶ S.v538031 j) : Prop :=
  ∀ C ∈ irreducibleComponents ↥(S.w917469 i),
    ∀ η : ↥(S.w917469 i), IsGenericPoint η C →
      f.base ((S.w440371 i).base η) ∉ ((S.w558126 j).support : Set ↥(S.v538031 j))

private theorem w874596 (i j : ℕ)
    (f : S.v538031 i ⟶ S.v538031 j) (h : w876509 S i j f) :
    w844429 S i j f := by
  intro C hC _ η hη
  exact h C hC η hη

private theorem w566373 [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ l ≤ S.v725453, AlgebraicGeometry.IsNoetherian (S.v538031 l)) (i j : ℕ) (hi : i < S.v725453)
    (f : S.v538031 i ⟶ S.v538031 j) (hf : w844429 S i j f) :
    w876509 S (i + 1) j (S.w034668 i ≫ f) := by
  intro C hC η hη
  obtain ⟨C', hC', hgen, hfr⟩ := S.w478564 hN i hi C hC η hη
  have hnot := hf C' hC' hfr ((S.w630109 i).base η) hgen
  have w539633 : (S.w440371 i).base ((S.w630109 i).base η)
      = (S.w034668 i).base ((S.w440371 (i + 1)).base η) := by
    have h2 : (S.w630109 i ≫ S.w440371 i).base η
        = (S.w440371 (i + 1) ≫ S.w034668 i).base η := by
      rw [S.w744473 i]
    exact h2
  rw [w539633] at hnot
  exact hnot

theorem w068049 [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.v725453, AlgebraicGeometry.IsNoetherian (S.v538031 j)) (j n : ℕ)
    (hjn : j + n + 1 ≤ S.v725453) (C : Set ↥(S.w917469 (j + n + 1)))
    (hC : C ∈ irreducibleComponents ↥(S.w917469 (j + n + 1)))
    (η : ↥(S.w917469 (j + n + 1))) (hη : IsGenericPoint η C) :
    (S.w530655 j (n + 1)).base ((S.w440371 (j + n + 1)).base η) ∉
      ((S.w558126 j).support : Set ↥(S.v538031 j)) := by
  have key : ∀ m : ℕ, j + m + 1 ≤ S.v725453 →
      w876509 S (j + m + 1) j (S.w530655 j (m + 1)) := by
    intro m
    induction m with
    | zero =>
      intro hm C₀ hC₀ w009972 w604525
      obtain ⟨C', hC', hgen, hfr⟩ :=
        S.w478564 hN (j + 0) (by omega) C₀ hC₀ w009972 w604525
      have hnot := S.w425429 (j + 0) C' hC' hfr
        ((S.w630109 (j + 0)).base w009972) hgen
      have w539633 : (S.w440371 (j + 0)).base ((S.w630109 (j + 0)).base w009972)
          = (S.w034668 (j + 0)).base ((S.w440371 (j + 0 + 1)).base w009972) := by
        have h2 : (S.w630109 (j + 0) ≫ S.w440371 (j + 0)).base w009972
            = (S.w440371 (j + 0 + 1) ≫ S.w034668 (j + 0)).base w009972 := by
          rw [S.w744473 (j + 0)]
        exact h2
      rw [S.w493480 j 0, S.w885867, Category.comp_id, ← w539633]
      exact hnot
    | succ p ih =>
      intro hm
      have hw : w844429 S (j + (p + 1)) j (S.w530655 j (p + 1)) :=
        w874596 S (j + p + 1) j
          (S.w530655 j (p + 1)) (ih (by omega))
      exact w566373 S hN (j + (p + 1)) j (by omega)
        (S.w530655 j (p + 1)) hw
  exact key n hjn C hC η hη

end w534533

end w947660

end
