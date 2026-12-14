import Mathlib
import R.M29553
import R.M88821
import R.M60657
import R.M91866
import R.M91027
import R.M01475
import R.M19847
import R.M99152
import R.M75610
import R.M69250
import R.M20159
import R.M31313
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

private theorem w776768 {W : Type*} [TopologicalSpace W] {s a b : Set W}
    (hs : IsIrreducible s) (ha : IsClosed a) (hb : IsClosed b) (h : s ⊆ a ∪ b) :
    s ⊆ a ∨ s ⊆ b :=
  isPreirreducible_iff_isClosed_union_isClosed.mp hs.2 a b ha hb h

private theorem w543574 {W : Type*} [TopologicalSpace W]
    {s : Set W} (hs : IsIrreducible s) (F : Finset (Set W))
    (w005232 : ∀ Z ∈ F, IsClosed Z) (hsub : s ⊆ ⋃₀ (F : Set (Set W))) :
    ∃ Z ∈ F, s ⊆ Z := by
  classical
  revert w005232 hsub
  refine Finset.induction_on F ?_ ?_
  · intro _ w117265
    obtain ⟨x, hx⟩ := hs.1
    have hx' := w117265 hx
    simp at hx'
  · intro a G _ ih w754823 w117265
    have w399587 : IsClosed a := w754823 a (Finset.mem_insert_self a G)
    have w675883 : ∀ Z ∈ G, IsClosed Z := fun Z w512847 => w754823 Z (Finset.mem_insert_of_mem w512847)
    have w846610 : IsClosed (⋃₀ ((G : Finset (Set W)) : Set (Set W))) := by
      rw [Set.sUnion_eq_biUnion]
      exact Set.Finite.isClosed_biUnion G.finite_toSet (fun Z w512847 => w675883 Z w512847)
    have w804401 : s ⊆ a ∪ ⋃₀ ((G : Finset (Set W)) : Set (Set W)) := by
      intro y hy
      have hy' := w117265 hy
      rw [Finset.coe_insert, Set.sUnion_insert] at hy'
      exact hy'
    rcases w776768 hs w399587 w846610 w804401 with hh | hh
    · exact ⟨a, Finset.mem_insert_self a G, hh⟩
    · obtain ⟨Z, w512847, w796781⟩ := ih w675883 hh
      exact ⟨Z, Finset.mem_insert_of_mem w512847, w796781⟩

theorem w175242 {W : Type*} [TopologicalSpace W]
    {s : Set W} (hs : IsIrreducible s) {F : Set (Set W)} (hF : F.Finite)
    (w005232 : ∀ Z ∈ F, IsClosed Z) (hsub : s ⊆ ⋃₀ F) :
    ∃ Z ∈ F, s ⊆ Z := by
  classical
  obtain ⟨Z, w512847, w862527⟩ :=
    w543574 hs hF.toFinset
      (fun Z w512847 => w005232 Z (hF.mem_toFinset.mp w512847))
      (by
        intro y hy
        obtain ⟨Z, w483802, w687878⟩ := hsub hy
        refine ⟨Z, ?_, w687878⟩
        simpa only [Finset.mem_coe, Set.Finite.mem_toFinset] using w483802)
  exact ⟨Z, hF.mem_toFinset.mp w512847, w862527⟩

private theorem w861362 {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {f : X → Z} (hf : Topology.IsClosedEmbedding f) {u : Set X} (hu : IsOpen u) :
    ∃ U : Set Z, IsOpen U ∧ f ⁻¹' U = u :=
  hf.isInducing.isOpen_iff.mp hu

theorem w384578 {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] {f : X → Z} (hf : Topology.IsClosedEmbedding f) {t : Set Z}
    (w086314 : t ⊆ Set.range f) (ht : IsPreirreducible t) :
    IsPreirreducible (f ⁻¹' t) := by
  intro u v hu w573381 w905690 w401429
  obtain ⟨U, hU, w382373⟩ := w861362 hf hu
  obtain ⟨V, hV, w833412⟩ := w861362 hf w573381
  obtain ⟨x, hxt, hxu⟩ := w905690
  obtain ⟨y, w500833, hyv⟩ := w401429
  have hxU : f x ∈ U := by
    have hx' : x ∈ f ⁻¹' U := by rw [w382373]; exact hxu
    exact hx'
  have hyV : f y ∈ V := by
    have hy' : y ∈ f ⁻¹' V := by rw [w833412]; exact hyv
    exact hy'
  obtain ⟨z, hzt, w453528, hzV⟩ := ht U V hU hV ⟨f x, hxt, hxU⟩ ⟨f y, w500833, hyV⟩
  obtain ⟨w, rfl⟩ := w086314 hzt
  refine ⟨w, hzt, ?_, ?_⟩
  · have hw : w ∈ f ⁻¹' U := w453528
    rw [w382373] at hw
    exact hw
  · have hw : w ∈ f ⁻¹' V := hzV
    rw [w833412] at hw
    exact hw

theorem w803019 {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] {f : X → Z} (hf : Topology.IsClosedEmbedding f) {t : Set Z}
    (w086314 : t ⊆ Set.range f) (ht : IsIrreducible t) :
    IsIrreducible (f ⁻¹' t) := by
  refine ⟨?_, w384578 hf w086314 ht.2⟩
  obtain ⟨z, hz⟩ := ht.1
  obtain ⟨w, rfl⟩ := w086314 hz
  exact ⟨w, hz⟩

theorem w258909 (A : w940945.{u})
    (w246726 : w975425.{u}) (w937731 : w544082.{u})
    (w387345 : w650846.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ) :
    (w322038.w657387 A w246726 w937731 w387345 k Y w864074).w480388 i ⊆
      irreducibleComponents ↥((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w917469 i) := by
  intro C hC
  exact (((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w920117 i C).mp hC).1

theorem w127432 (A : w940945.{u})
    (w246726 : w975425.{u}) (w937731 : w544082.{u})
    (w387345 : w650846.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ) :
    Topology.IsClosedEmbedding ⇑((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w715223 i).base :=
  AlgebraicGeometry.Scheme.Hom.isClosedEmbedding
    ((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w656670 i).subschemeι

theorem w246163 (A : w940945.{u})
    (w246726 : w975425.{u}) (w937731 : w544082.{u})
    (w387345 : w650846.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ)
    (hi : i < (w322038.w657387 A w246726 w937731 w387345 k Y w864074).v725453) :
    Set.range ⇑((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w715223 i).base =
      ⋃₀ ((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w480388 i) := by
  have w832062 : TopologicalSpace.NoetherianSpace
      ↥((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w917469 i) :=
    w534533.w416817 ((w697795 w246726 w937731 w387345 k Y w864074).w386473 A)
      (w315883.w737462 (w697795 w246726 w937731 w387345 k Y w864074) A) i
      (le_of_lt hi)
  have h1 : Set.range ⇑((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w715223 i).base =
      (((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w656670 i).support :
        Set ↥((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w917469 i)) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι
      ((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w656670 i)
  rw [h1, w322038.w814144, Scheme.IdealSheafData.coe_support_vanishingIdeal,
    w322038.w175597, w322038.w938959]

theorem w987318 (A : w940945.{u}) (hA : w969571 A)
    (w246726 : w975425.{u}) (w937731 : w544082.{u})
    (w387345 : w650846.{u}) :
    w525470 A w246726 w937731 w387345 := by
  intro k _ _ Y w864074 _ _ _ _
  show (w322038.w657387 A w246726 w937731 w387345 k Y w864074).w673570
      (w322038.w657387 A w246726 w937731 w387345 k Y w864074).v725453 = ⊤
  have htop : (w315883.w625821 k Y w864074 (w697795 w246726 w937731 w387345 k Y w864074) A).ideal
      ((w697795 w246726 w937731 w387345 k Y w864074).w386473 A).v725453 = ⊤ := by
    have h := hA.w666222 k (w697795 w246726 w937731 w387345 k Y w864074).w210473
      (w697795 w246726 w937731 w387345 k Y w864074).w398194
      (AlgebraicGeometry.Scheme.Hom.ker (w697795 w246726 w937731 w387345 k Y w864074).emb)
      (w697795 w246726 w937731 w387345 k Y w864074).w607529
      ([] : List (w697795 w246726 w937731 w387345 k Y w864074).w210473.IdealSheafData)
      (w697795 w246726 w937731 w387345 k Y w864074).w113245
    rw [w165114.w433139] at h
    exact h
  have hno : ∀ C : Set ↥((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w917469
        (w322038.w657387 A w246726 w937731 w387345 k Y w864074).v725453),
      C ∉ irreducibleComponents ↥((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w917469
        (w322038.w657387 A w246726 w937731 w387345 k Y w864074).v725453) := by
    intro C hC
    obtain ⟨ξ, hξ⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents _ hC)
    have w201849 : IsClosed (⇑(((w697795 w246726 w937731 w387345 k Y w864074).w386473 A).w440371
        ((w697795 w246726 w937731 w387345 k Y w864074).w386473 A).v725453).base '' C) :=
      (w534533.w654728
        ((w697795 w246726 w937731 w387345 k Y w864074).w386473 A) _).isClosedMap _
        (isClosed_of_mem_irreducibleComponents _ hC)
    obtain ⟨-, w472461⟩ := w315883.w522232 (w697795 w246726 w937731 w387345 k Y w864074) A
      ((w697795 w246726 w937731 w387345 k Y w864074).w386473 A).v725453 le_rfl C hC ξ hξ w201849
    rw [htop] at w472461
    have w254759 : (0 : ℕ∞) = 1 := (w915864 _).symm.trans w472461
    simp at w254759
  have : IsEmpty ↥((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w917469
      (w322038.w657387 A w246726 w937731 w387345 k Y w864074).v725453) := by
    constructor
    intro x
    exact hno (irreducibleComponent x) (irreducibleComponent_mem_irreducibleComponents x)
  have hsupp : (((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w673570
      (w322038.w657387 A w246726 w937731 w387345 k Y w864074).v725453).support :
      Set ↥((w322038.w657387 A w246726 w937731 w387345 k Y w864074).v538031
        (w322038.w657387 A w246726 w937731 w387345 k Y w864074).v725453)) = ∅ := by
    rw [← AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι]
    exact Set.range_eq_empty _
  exact (Scheme.IdealSheafData.w241542 _).mpr hsupp

theorem w208889 (A : w940945.{u})
    (w246726 : w975425.{u}) (w937731 : w544082.{u})
    (w387345 : w650846.{u}) :
    w049527 A w246726 w937731 w387345 := by
  intro k _ _ Y w864074 _ _ _ _ i hi j hj C hC w330307
  have hle : i ≤ (w322038.w657387 A w246726 w937731 w387345 k Y w864074).v725453 := le_of_lt hi
  have w832062 : TopologicalSpace.NoetherianSpace
      ↥((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w917469 i) :=
    w534533.w416817 ((w697795 w246726 w937731 w387345 k Y w864074).w386473 A)
      (w315883.w737462 (w697795 w246726 w937731 w387345 k Y w864074) A) i hle
  have hfemb : Topology.IsClosedEmbedding
      ⇑((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w715223 i).base :=
    w127432 A w246726 w937731 w387345 k Y w864074 i
  have hrange : Set.range ⇑((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w715223 i).base =
      ⋃₀ ((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w480388 i) :=
    w246163 A w246726 w937731 w387345 k Y w864074 i hi
  have w126265 : (w322038.w657387 A w246726 w937731 w387345 k Y w864074).w480388 i ⊆
      irreducibleComponents ↥((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w917469 i) :=
    w258909 A w246726 w937731 w387345 k Y w864074 i
  have hfin : ((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w480388 i).Finite :=
    (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents).subset w126265
  have w714616 : IsIrreducible C := hC.1
  have w926464 :
      IsIrreducible (⇑((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w715223 i).base '' C) :=
    w714616.image _ hfemb.continuous.continuousOn
  obtain ⟨C₀, w276361, w220143⟩ :=
    w175242 w926464 hfin
      (fun Z w512847 => isClosed_of_mem_irreducibleComponents _ (w126265 w512847))
      (by rw [← hrange]; exact Set.image_subset_range _ _)
  have w037634 : C₀ ∈ irreducibleComponents
      ↥((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w917469 i) := w126265 w276361
  have w898688 :
      C₀ ⊆ Set.range ⇑((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w715223 i).base := by
    rw [hrange]
    exact Set.subset_sUnion_of_mem w276361
  have hpre : IsIrreducible
      (⇑((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w715223 i).base ⁻¹' C₀) :=
    w803019 hfemb w898688 w037634.1
  have w535141 : C ⊆ ⇑((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w715223 i).base ⁻¹' C₀ :=
    fun z hz => w220143 ⟨z, hz, rfl⟩
  have w794002 : ⇑((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w715223 i).base ⁻¹' C₀ ⊆ C :=
    hC.2 hpre w535141
  have w102701 : ⇑((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w715223 i).base '' C = C₀ := by
    refine Set.Subset.antisymm w220143 ?_
    intro z hz
    obtain ⟨w, rfl⟩ := w898688 hz
    exact ⟨w, w794002 hz, rfl⟩
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober w037634.1 (isClosed_of_mem_irreducibleComponents _ w037634)
  have w276298 : ξ ∈ ⇑((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w715223 i).base '' C := by
    rw [w102701]
    exact hξ.mem
  obtain ⟨w, w932404, hw⟩ := w276298
  have hmem : ((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w440371 i).base ξ ∈
      ⇑((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w715223 i ≫
        (w322038.w657387 A w246726 w937731 w387345 k Y w864074).w440371 i).base '' C := by
    refine ⟨w, w932404, ?_⟩
    show ((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w440371 i).base
        (((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w715223 i).base w) =
      ((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w440371 i).base ξ
    rw [hw]
  have hx := w330307 hmem
  have w798851 := w534533.w218428
    ((w697795 w246726 w937731 w387345 k Y w864074).w386473 A)
    (w315883.w737462 (w697795 w246726 w937731 w387345 k Y w864074) A) i hle
    C₀ w037634 ξ hξ
  exact w315883.w401859 (w697795 w246726 w937731 w387345 k Y w864074) A i hle
    (((w322038.w657387 A w246726 w937731 w387345 k Y w864074).v064836 i).get ⟨j, hj⟩)
    (List.get_mem ..) _ hx w798851

end w947660

end
