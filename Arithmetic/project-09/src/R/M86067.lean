import Mathlib
import R.M97060

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

private theorem w885345 {X Y : Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.Flat f] :
    GeneralizingMap (fun x : ↥X => f x) :=
  AlgebraicGeometry.Flat.generalizingMap f

theorem w379149
    {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : GeneralizingMap (fun x : ↥X => f x))
    {C : Set ↥X} (hC : C ∈ irreducibleComponents ↥X) :
    closure ((fun x : ↥X => f x) '' C) ∈ irreducibleComponents ↥Y := by
  have hcont : Continuous (fun x : ↥X => f x) := f.continuous
  have w714616 : IsIrreducible C := hC.1
  have w357194 : ∀ ⦃b : Set ↥X⦄, IsIrreducible b → C ≤ b → b ≤ C := hC.2
  have w746262 : closure C = C :=
    subset_antisymm (w357194 w714616.closure subset_closure) subset_closure
  have w646953 : IsClosed C := by rw [← w746262]; exact isClosed_closure
  obtain ⟨η, hη⟩ := QuasiSober.sober w714616 w646953
  have w018422 : closure ({η} : Set ↥X) = C := hη
  have w564544 : η ∈ C := by rw [← w018422]; exact subset_closure rfl
  have key : closure ((fun x : ↥X => f x) '' C) = closure ({f η} : Set ↥Y) := by
    have h1 : (fun x : ↥X => f x) '' C ⊆ closure ({f η} : Set ↥Y) := by
      rw [← w018422]
      intro w hw
      have w503105 := image_closure_subset_closure_image hcont hw
      rwa [Set.image_singleton] at w503105
    have h2 : ({f η} : Set ↥Y) ⊆ (fun x : ↥X => f x) '' C :=
      Set.singleton_subset_iff.mpr (Set.mem_image_of_mem _ w564544)
    exact subset_antisymm (closure_minimal h1 isClosed_closure) (closure_mono h2)
  have hmax : ∀ y : ↥Y, y ⤳ f η → y = f η := by
    intro y hy
    obtain ⟨x', w304687, hfx'⟩ := hf hy
    have h1 : η ∈ closure ({x'} : Set ↥X) := specializes_iff_mem_closure.mp w304687
    have h2 : C ⊆ closure ({x'} : Set ↥X) := by
      rw [← w018422]
      exact closure_minimal (Set.singleton_subset_iff.mpr h1) isClosed_closure
    have h3 : closure ({x'} : Set ↥X) ⊆ C := w357194 isIrreducible_singleton.closure h2
    have w396706 : x' ∈ C := h3 (subset_closure rfl)
    have w365503 : η ⤳ x' := specializes_iff_mem_closure.mpr (by rw [w018422]; exact w396706)
    have hA : nhds x' ≤ nhds η := w304687
    have hB : nhds η ≤ nhds x' := w365503
    have w627888 : Inseparable x' η := le_antisymm hA hB
    have hxx : x' = η := w627888.eq
    rw [← hfx', hxx]
  rw [key]
  refine ⟨isIrreducible_singleton.closure, ?_⟩
  intro Z w512847 hsub
  have hZ' : IsIrreducible Z := w512847
  have w117265 : closure ({f η} : Set ↥Y) ⊆ Z := hsub
  obtain ⟨z, hz⟩ := QuasiSober.sober hZ'.closure isClosed_closure
  have hz' : closure ({z} : Set ↥Y) = closure Z := hz
  have h1 : f η ∈ closure ({z} : Set ↥Y) := by
    rw [hz']
    exact subset_closure (w117265 (subset_closure rfl))
  have h2 : z = f η := hmax z (specializes_iff_mem_closure.mpr h1)
  show Z ⊆ closure ({f η} : Set ↥Y)
  intro w hw
  rw [← h2, hz']
  exact subset_closure hw

theorem v965450 {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData) :
    ((I.comap f).support : Set ↥X) = (fun x : ↥X => f x) ⁻¹' (I.support : Set ↥Y) := by
  rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap I f]
  rfl

namespace w378854

theorem w981179 {X Y : Scheme.{u}} {I : Y.IdealSheafData}
    (hI : w378854 I) (f : X ⟶ Y)
    (hf : GeneralizingMap (fun x : ↥X => f x)) :
    w378854 (I.comap f) := by
  intro T hT hsub
  have w117265 : closure ((fun x : ↥X => f x) '' T) ⊆ (I.support : Set ↥Y) := by
    refine closure_minimal ?_ I.support.2
    rintro _ ⟨x, w254762, rfl⟩
    have hx : x ∈ ((I.comap f).support : Set ↥X) := hsub w254762
    rw [v965450 f I] at hx
    exact hx
  exact hI _ (w379149 f hf hT) w117265

theorem w907255 {X Y : Scheme.{u}} {I : Y.IdealSheafData}
    (hI : w378854 I) (f : X ⟶ Y) [AlgebraicGeometry.Flat f] :
    w378854 (I.comap f) :=
  hI.w981179 f (w885345 f)

theorem w664295 {X Y : Scheme.{u}} {I : Y.IdealSheafData}
    (hI : w378854 I) (f : X ⟶ Y) [AlgebraicGeometry.IsOpenImmersion f] :
    w378854 (I.comap f) :=
  hI.w981179 f f.isOpenEmbedding.generalizingMap

end w378854

theorem w201319
    {X Y : Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.Flat f]
    {C : Set ↥X} (hC : C ∈ irreducibleComponents ↥X) :
    closure ((fun x : ↥X => f x) '' C) ∈ irreducibleComponents ↥Y :=
  w379149 f (w885345 f) hC

end w947660
