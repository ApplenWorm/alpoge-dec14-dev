import Mathlib

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

theorem w985595
    {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : GeneralizingMap (fun x : ↥X => f x))
    {C : Set ↥Y} (hC : C ∈ irreducibleComponents ↥Y) (x : ↥X) :
    (fun x : ↥X => f x) x ∈ C ↔
      ∃ C' : Set ↥X, C' ∈ irreducibleComponents ↥X ∧ x ∈ C' ∧
        closure ((fun x : ↥X => f x) '' C') = C := by
  have hcont : Continuous (fun x : ↥X => f x) := f.base.hom.continuous
  constructor
  · intro hx
    obtain ⟨η, hη⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents C hC)
    have w018422 : closure ({η} : Set ↥Y) = C := hη
    have w940419 : (fun x : ↥X => f x) x ∈ closure ({η} : Set ↥Y) := by
      rw [w018422]
      exact hx
    have hspec : η ⤳ (fun x : ↥X => f x) x := specializes_iff_mem_closure.mpr w940419
    obtain ⟨x', w117079, hfx'⟩ := hf hspec
    refine ⟨irreducibleComponent x', irreducibleComponent_mem_irreducibleComponents x',
      ?_, ?_⟩
    · have hsub : closure ({x'} : Set ↥X) ⊆ irreducibleComponent x' :=
        closure_minimal (Set.singleton_subset_iff.2 mem_irreducibleComponent)
          isClosed_irreducibleComponent
      exact hsub (specializes_iff_mem_closure.mp w117079)
    · have hsub : C ⊆ closure ((fun x : ↥X => f x) '' irreducibleComponent x') := by
        rw [← w018422]
        refine closure_minimal (Set.singleton_subset_iff.2 ?_) isClosed_closure
        exact subset_closure ⟨x', mem_irreducibleComponent, hfx'⟩
      have hirr : IsIrreducible (closure ((fun x : ↥X => f x) '' irreducibleComponent x')) :=
        (isIrreducible_irreducibleComponent.image (fun x : ↥X => f x)
          hcont.continuousOn).closure
      exact Set.Subset.antisymm (hC.2 hirr hsub) hsub
  · rintro ⟨C', -, w298559, rfl⟩
    exact subset_closure ⟨x, w298559, rfl⟩

theorem w358498
    {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : GeneralizingMap (fun x : ↥X => f x))
    {C : Set ↥Y} (hC : C ∈ irreducibleComponents ↥Y) :
    (fun x : ↥X => f x) ⁻¹' C =
      ⋃₀ {C' : Set ↥X | C' ∈ irreducibleComponents ↥X ∧
        closure ((fun x : ↥X => f x) '' C') = C} := by
  refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨C', hC', w298559, w005232⟩ :=
      (w985595 f hf hC x).1 hx
    exact ⟨C', ⟨hC', w005232⟩, w298559⟩
  · obtain ⟨C', ⟨hC', w005232⟩, w298559⟩ := hx
    exact (w985595 f hf hC x).2
      ⟨C', hC', w298559, w005232⟩

theorem w592859
    {X Y : Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.Flat f]
    {C : Set ↥Y} (hC : C ∈ irreducibleComponents ↥Y) (x : ↥X) :
    (fun x : ↥X => f x) x ∈ C ↔
      ∃ C' : Set ↥X, C' ∈ irreducibleComponents ↥X ∧ x ∈ C' ∧
        closure ((fun x : ↥X => f x) '' C') = C := by
  have hf : GeneralizingMap (fun x : ↥X => f x) :=
    AlgebraicGeometry.Flat.generalizingMap (f := f)
  exact w985595 f hf hC x

theorem w789120
    {X Y : Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.Flat f]
    {C : Set ↥Y} (hC : C ∈ irreducibleComponents ↥Y) :
    (fun x : ↥X => f x) ⁻¹' C =
      ⋃₀ {C' : Set ↥X | C' ∈ irreducibleComponents ↥X ∧
        closure ((fun x : ↥X => f x) '' C') = C} := by
  refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨C', hC', w298559, w005232⟩ :=
      (w592859 f hC x).1 hx
    exact ⟨C', ⟨hC', w005232⟩, w298559⟩
  · obtain ⟨C', ⟨hC', w005232⟩, w298559⟩ := hx
    exact (w592859 f hC x).2 ⟨C', hC', w298559, w005232⟩

end w947660
