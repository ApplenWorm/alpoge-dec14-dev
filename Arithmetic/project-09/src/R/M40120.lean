import Mathlib
import R.M17303
import R.M66304
import R.M53536
import R.M28711
import R.M86799
import R.M97060
import R.M75363
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {Z : X.IdealSheafData}
  {E : List X.IdealSheafData}

theorem w323113 (w512847 : w537593 p Z E) (hπ : w718279 π Z) :
    w537593 (π ≫ p) (w642662 π Z) [] := by
  rw [w831326]
  intro x hx
  rw [w319826] at hx
  have hy : π.base x ∈ Z.support := by
    simp only [Scheme.IdealSheafData.support_comap] at hx
    exact hx
  obtain ⟨U, hyU, m, c, a, S, -, -, -, hZU⟩ := w512847.w196662 hy
  have hxU : x ∈ (TopologicalSpace.Opens.map π.base).obj U := hyU
  obtain ⟨s, hs, hxs⟩ := w286857 π c S hπ hZU x hxU
  refine ⟨(w966279 π c S hπ hZU s hs).domain, hxs, m,
    (w966279 π c S hπ hZU s hs).w667821, fun _ => none, {s}, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro i hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro i hi
    exact absurd hi (Nat.not_lt_zero i)
  · exact w248731.w040769
      (w966279 π c S hπ hZU s hs) Z hs hZU

theorem w371951 (w512847 : w537593 p Z E) (hπ : w718279 π Z) :
    w208929 (π ≫ p) (w642662 π Z) := by
  have hsmooth : Smooth ((w642662 π Z).subschemeι ≫ (π ≫ p)) :=
    w283135 (w642662 π Z) []
      (w323113 w512847 hπ)
  have w846563 : w700544 (w642662 π Z) := by
    rw [w319826]
    exact hπ.1
  exact (w887372 (π ≫ p) (w642662 π Z)).mpr ⟨w846563, hsmooth⟩

private theorem w635565 {Y : Scheme.{u}} {K : Type u}
    [Field K] {q : Y ⟶ Spec (CommRingCat.of K)} {V : Y.Opens} {n : ℕ} (c : w624375 q V n) :
    Smooth (V.ι ≫ q) := by
  have := c.w790410
  have w387345 : Smooth c.map := inferInstance
  have hsa : Smooth (w382548 K n) := w648538 K n
  rw [← c.w876678]
  infer_instance

theorem w335140 [Smooth p] (w512847 : w537593 p Z E) (hπ : w718279 π Z) :
    Smooth (π ≫ p) := by
  have key : ∀ x : ↥X₁, ∃ V : X₁.Opens, x ∈ V ∧ Smooth (V.ι ≫ (π ≫ p)) := by
    intro x
    by_cases hxs : π.base x ∈ Z.support
    · obtain ⟨U, hyU, m, c, a, S, -, -, -, hZU⟩ := w512847.w196662 hxs
      have hxU : x ∈ (TopologicalSpace.Opens.map π.base).obj U := hyU
      obtain ⟨s, hs, hxB⟩ := w286857 π c S hπ hZU x hxU
      exact ⟨(w966279 π c S hπ hZU s hs).domain, hxB,
        w635565 (w966279 π c S hπ hZU s hs).w667821⟩
    · refine ⟨π ⁻¹ᵁ Z.support.compl, hxs, ?_⟩
      have : IsIso (AlgebraicGeometry.morphismRestrict π Z.support.compl) :=
        w611029 X X₁ π Z hπ
      have h1 : (π ⁻¹ᵁ Z.support.compl).ι ≫ (π ≫ p) =
          AlgebraicGeometry.morphismRestrict π Z.support.compl ≫
            (Scheme.Opens.ι Z.support.compl ≫ p) := by
        rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
      rw [h1]
      infer_instance
  choose U hU w387345 using key
  have w292569 : iSup U = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hU x⟩
  exact w837775 (π ≫ p) U w292569 w387345

theorem w381393
    (w512847 : w537593 p Z ([] : List X.IdealSheafData)) (hπ : w718279 π Z) :
    w208929 (π ≫ p) (w642662 π Z) :=
  w371951 w512847 hπ

theorem w819060 [Smooth p]
    (w512847 : w537593 p Z ([] : List X.IdealSheafData)) (hπ : w718279 π Z) :
    Smooth (π ≫ p) :=
  w335140 w512847 hπ

end w947660
