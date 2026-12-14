import Mathlib
import R.M92452
import R.M09175
import R.M25534
import R.M73586
import R.M88821
import R.M10459
import R.M91027
import R.M01475
import R.M75610
import R.M36604
import R.M69250
import R.M20159
import R.M31313

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

theorem w545677 {X : Type*} [TopologicalSpace X] [QuasiSober X]
    {V : Set X} (h : ∀ C ∈ irreducibleComponents X, ∀ η : X, IsGenericPoint η C → η ∈ V) :
    Dense V := by
  intro x
  have hirr : IsIrreducible (irreducibleComponent x) := isIrreducible_irreducibleComponent
  have w005232 : IsClosed (irreducibleComponent x) := isClosed_irreducibleComponent
  obtain ⟨η, hη⟩ := QuasiSober.sober hirr w005232
  have hmem : η ∈ V :=
    h _ (irreducibleComponent_mem_irreducibleComponents x) η hη
  have hx : x ∈ closure ({η} : Set X) := by
    have w018422 : closure ({η} : Set X) = irreducibleComponent x := hη
    rw [w018422]
    exact mem_irreducibleComponent
  exact closure_mono (Set.singleton_subset_iff.mpr hmem) hx

theorem w130667 {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] {U : Set X} (hUo : IsOpen U) (w563258 : Dense U)
    {C : Set X} (hC : C ∈ irreducibleComponents X) {η : X} (hη : IsGenericPoint η C) :
    η ∈ U := by
  obtain ⟨y, w567796, hyU⟩ := w917698 w563258 hC
  have hy : y ∈ closure ({η} : Set X) := by
    have w018422 : closure ({η} : Set X) = C := hη
    rw [w018422]
    exact w567796
  obtain ⟨z, w453528, hz⟩ := mem_closure_iff.mp hy U hUo hyU
  rw [Set.mem_singleton_iff] at hz
  exact hz ▸ w453528

theorem w651266 {X W : Type*} [TopologicalSpace X] [TopologicalSpace W]
    {f : X → W} (hf : Continuous f) {C : Set X} {η : X} (hη : IsGenericPoint η C)
    (w005232 : IsClosed (f '' C)) :
    IsGenericPoint (f η) (f '' C) := by
  have w018422 : closure ({η} : Set X) = C := hη
  have w564544 : η ∈ C := by
    rw [← w018422]
    exact subset_closure (Set.mem_singleton_iff.mpr rfl)
  show closure ({f η} : Set W) = f '' C
  apply Set.Subset.antisymm
  · exact w005232.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr ⟨η, w564544, rfl⟩)
  · have hcont : f '' closure ({η} : Set X) ⊆ closure (f '' ({η} : Set X)) :=
      image_closure_subset_closure_image hf
    rw [Set.image_singleton] at hcont
    rw [← w018422]
    exact hcont

theorem w188051 {X W : Type*} [TopologicalSpace X]
    [TopologicalSpace W] {f : X → W} (hf : Topology.IsClosedEmbedding f) {F : Set (Set W)}
    (hF : ∀ Z ∈ F, Z ∈ irreducibleComponents W) (w916552 : ⋃₀ F = Set.range f)
    {C : Set X} (hC : C ∈ irreducibleComponents X) {η : X} (hη : IsGenericPoint η C) :
    ∃ Z ∈ F, IsGenericPoint (f η) Z := by
  have w018422 : closure ({η} : Set X) = C := hη
  have w564544 : η ∈ C := by
    rw [← w018422]
    exact subset_closure (Set.mem_singleton_iff.mpr rfl)
  have hmem : f η ∈ ⋃₀ F := by
    rw [w916552]
    exact ⟨η, rfl⟩
  obtain ⟨Z, w483802, w512847⟩ := hmem
  refine ⟨Z, w483802, ?_⟩
  have w273757 : Z ∈ irreducibleComponents W := hF Z w483802
  have w407894 : IsClosed Z := isClosed_of_mem_irreducibleComponents Z w273757
  have w648673 : Z ⊆ Set.range f := by
    intro w hw
    rw [← w916552]
    exact ⟨Z, w483802, hw⟩
  have hpre : IsIrreducible (f ⁻¹' Z) :=
    w803019 hf w648673 w273757.1
  have hsub : C ⊆ f ⁻¹' Z := by
    rw [← w018422]
    exact (w407894.preimage hf.continuous).closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr w512847)
  have heq : f ⁻¹' Z = C := Set.Subset.antisymm (hC.2 hpre hsub) hsub
  have w102701 : f '' C = Z := by
    rw [← heq, Set.image_preimage_eq_of_subset w648673]
  have hgen : IsGenericPoint (f η) (f '' C) :=
    w651266 hf.continuous hη (by rw [w102701]; exact w407894)
  rwa [w102701] at hgen

theorem w257511 {X W : Type*} [TopologicalSpace X]
    [TopologicalSpace W] {f : X → W} (hf : Topology.IsOpenEmbedding f)
    {C : Set X} (hC : C ∈ irreducibleComponents X) {η : X} (hη : IsGenericPoint η C) :
    ∃ D ∈ irreducibleComponents W, IsGenericPoint (f η) D := by
  have w018422 : closure ({η} : Set X) = C := hη
  have hmax : ∀ E : Set W, IsIrreducible E → closure ({f η} : Set W) ⊆ E →
      E ⊆ closure ({f η} : Set W) := by
    intro E hE hsub
    have w922521 : f η ∈ E := hsub (subset_closure (Set.mem_singleton_iff.mpr rfl))
    have w713276 : (E ∩ Set.range f).Nonempty := ⟨f η, w922521, ⟨η, rfl⟩⟩
    have w985351 : E ⊆ closure (E ∩ Set.range f) :=
      subset_closure_inter_of_isPreirreducible_of_isOpen hE.2 hf.isOpen_range w713276
    have hpre : IsPreirreducible (f ⁻¹' E) := hE.2.preimage hf
    have w537543 : η ∈ f ⁻¹' E := w922521
    have w457965 : IsIrreducible (closure (f ⁻¹' E)) :=
      ⟨⟨η, subset_closure w537543⟩, hpre.closure⟩
    have w535141 : C ⊆ closure (f ⁻¹' E) := by
      rw [← w018422]
      exact closure_mono (Set.singleton_subset_iff.mpr w537543)
    have w266882 : closure (f ⁻¹' E) ⊆ C := hC.2 w457965 w535141
    have h1 : E ∩ Set.range f ⊆ f '' C := by
      rintro w ⟨w105981, x, rfl⟩
      exact ⟨x, w266882 (subset_closure w105981), rfl⟩
    have h2 : f '' C ⊆ closure ({f η} : Set W) := by
      have hcont : f '' closure ({η} : Set X) ⊆ closure (f '' ({η} : Set X)) :=
        image_closure_subset_closure_image hf.continuous
      rw [Set.image_singleton] at hcont
      rw [← w018422]
      exact hcont
    calc E ⊆ closure (E ∩ Set.range f) := w985351
      _ ⊆ closure (f '' C) := closure_mono h1
      _ ⊆ closure (closure ({f η} : Set W)) := closure_mono h2
      _ = closure ({f η} : Set W) := closure_closure
  exact ⟨closure ({f η} : Set W),
    ⟨isIrreducible_singleton.closure, fun E hE hsub => hmax E hE hsub⟩, rfl⟩

theorem w276886 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {w864074 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType w864074] (S : w322038 k Y w864074) :
    AlgebraicGeometry.IsOpenImmersion S.w362128 := by
  have h0 : CategoryTheory.IsIso
      (Limits.coprod.inl : S.w917469 0 ⟶ S.w755321 0) :=
    (Limits.coprod.rightUnitor (S.w917469 0)).isIso_inv
  have hiso : CategoryTheory.IsIso S.w362128 := by
    rw [w322038.w760223]
    infer_instance
  infer_instance

private theorem w392018 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {w864074 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType w864074] [AlgebraicGeometry.IsReduced Y]
    (S : w322038 k Y w864074)
    (hN : ∀ j ≤ S.v725453, AlgebraicGeometry.IsNoetherian (S.v538031 j)) (n : ℕ) :
    n ≤ S.v725453 → ∀ (C : Set ↥(S.w917469 n)),
      C ∈ irreducibleComponents ↥(S.w917469 n) → ∀ η : ↥(S.w917469 n),
      IsGenericPoint η C →
      ∃ D ∈ irreducibleComponents ↥(S.w917469 0),
        IsGenericPoint ((S.w346166 n).base η) D := by
  induction n with
  | zero =>
    intro _ C hC η hη
    exact ⟨C, hC, hη⟩
  | succ m ih =>
    intro hn C hC η hη
    have hm : m < S.v725453 := hn
    obtain ⟨C', hC', w728969, -⟩ :=
      w534533.w478564 S.w386473 (fun j hj => hN j hj) m hm C hC η hη
    obtain ⟨D, hD, w587854⟩ := ih (le_of_lt hm) C' hC' ((S.w630109 m).base η) w728969
    exact ⟨D, hD, w587854⟩

theorem w362132 (A : w940945.{u}) (w246726 : w975425.{u})
    (w937731 : w544082.{u}) (w387345 : w650846.{u}) :
    w636871 A w246726 w937731 w387345 := by
  intro k _ _ Y w864074 _ _ _ _ i hi
  have hY : AlgebraicGeometry.IsNoetherian Y := w811734 w864074
  apply w545677
  intro C hC η hη
  obtain ⟨Z, w512847, w656250⟩ :=
    w188051
      (w127432 A w246726 w937731 w387345 k Y w864074 i)
      (w258909 A w246726 w937731 w387345 k Y w864074 i)
      (w246163 A w246726 w937731 w387345 k Y w864074 i hi).symm hC hη
  have hZc := w258909 A w246726 w937731 w387345 k Y w864074 i w512847
  obtain ⟨D, hD, w587854⟩ :=
    w392018 (w322038.w657387 A w246726 w937731 w387345 k Y w864074)
      (fun j hj =>
        w329299 (w322038.w657387 A w246726 w937731 w387345 k Y w864074) j hj)
      i (le_of_lt hi) Z hZc _ w656250
  have := w276886 (w322038.w657387 A w246726 w937731 w387345 k Y w864074)
  obtain ⟨E, hE, w490346⟩ :=
    w257511
      (Scheme.Hom.isOpenEmbedding
        (w322038.w657387 A w246726 w937731 w387345 k Y w864074).w362128)
      hD w587854
  have w692779 : Dense ((w864074.smoothLocus : Set ↥Y)) := w864074.dense_smoothLocus_of_perfectField
  have hmem := w130667
    (U := (w864074.smoothLocus : Set ↥Y)) (w864074.smoothLocus).isOpen w692779 hE w490346
  rw [Set.mem_preimage, w322038.w958157]
  exact hmem

end w947660

end
