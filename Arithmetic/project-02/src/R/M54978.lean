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

def w931381 (d : w541013 k f s) (i : d.cover.I₀) :
    ((pullback s.v387898 (d.cover.f i) : Scheme.{u}) ≅ (d.seq i).top) :=
  (pullbackSymmetry s.v387898 (d.cover.f i)).trans (d.v836489 i).symm

theorem w243757 (d : w541013 k f s) (i : d.cover.I₀) :
    (d.w931381 i).hom ≫ (d.seq i).v387898 = pullback.snd s.v387898 (d.cover.f i) := by
  rw [w931381]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← d.w232685 i, Iso.inv_hom_id_assoc]
  exact pullbackSymmetry_hom_comp_fst _ _

theorem w293549 (d : w541013 k f s) : IsProper s.v387898 := by
  have key : ∀ i : d.cover.I₀, IsProper (d.seq i).v387898 := by
    intro i
    obtain ⟨-, h, -⟩ := d.w246929 i
    exact h
  obtain ⟨-, h2⟩ := (inferInstance :
    MorphismProperty.IsLocalAtTarget (@IsProper) Scheme.zariskiPrecoverage)
  refine h2 (R := d.cover.presieve₀) d.cover.mem₀ ?_
  intro U g _inst hg
  obtain ⟨i⟩ := hg
  rw [← d.w243757 i]
  have := key i
  infer_instance

end w541013

end w947660

end
