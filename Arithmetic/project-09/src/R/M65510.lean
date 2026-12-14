import Mathlib
import R.M27865
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace w947660

namespace w541013

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : w129261 X}

theorem w510140 (d : w541013 k f s) :
    Dense ((s.v387898 ⁻¹ᵁ f.smoothLocus : TopologicalSpace.Opens ↥(s.top)) : Set ↥(s.top)) := by
  rw [dense_iff_inter_open]
  intro V hV w536982
  obtain ⟨x, hxV⟩ := w536982
  obtain ⟨i, y, hy⟩ := d.w368527 x
  have hres := (d.w246929 i).2.2.2.1
  have hW : IsOpen (((d.w174448 i) ⁻¹ᵁ (⟨V, hV⟩ : TopologicalSpace.Opens ↥(s.top)) :
      TopologicalSpace.Opens ↥((d.seq i).top)) : Set ↥((d.seq i).top)) :=
    ((d.w174448 i) ⁻¹ᵁ (⟨V, hV⟩ : TopologicalSpace.Opens ↥(s.top))).2
  have w072924 : y ∈ (((d.w174448 i) ⁻¹ᵁ (⟨V, hV⟩ : TopologicalSpace.Opens ↥(s.top)) :
      TopologicalSpace.Opens ↥((d.seq i).top)) : Set ↥((d.seq i).top)) := by
    show (d.w174448 i).base y ∈ V
    rw [hy]
    exact hxV
  obtain ⟨z, w922698, hz2⟩ := dense_iff_inter_open.mp hres _ hW ⟨y, w072924⟩
  refine ⟨(d.w174448 i).base z, w922698, ?_⟩
  have hmem : ((d.seq i).v387898).base z ∈ (d.cover.f i) ⁻¹ᵁ f.smoothLocus := by
    rw [d.w273004 i]
    exact hz2
  have hbase : (s.v387898).base ((d.w174448 i).base z)
      = (d.cover.f i).base (((d.seq i).v387898).base z) := by
    have h := congrArg (fun m : (d.seq i).top ⟶ X => m.base z) (d.w159663 i)
    simpa using h
  show (s.v387898).base ((d.w174448 i).base z) ∈ f.smoothLocus
  rw [hbase]
  exact hmem

end w541013

end w947660

end
