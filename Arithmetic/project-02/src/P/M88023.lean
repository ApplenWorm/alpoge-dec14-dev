import P.M31453
import P.M13984

noncomputable section
namespace w439130.v240138
open Polynomial IntermediateField Module w139103
open scoped Polynomial.Bivariate

theorem w228514 (_h : w336878) : w819056 := by
  unfold w819056 w373576
  intro K L _ _ _ _ _ _ m Q R c hc
  have hG : c.G ∈ T R := w468405.2 fun i j => (hc.coeff i j).1
  have hh : c.h ∈ T R := w468405.2 fun i j => (hc.coeff i j).2
  have n0 : c.G.natDegree ≠ 0 := by rw [hc.degree]; exact (v948563 c hc.monic hc.degree hc.root).ne'
  have hst : ({c.φ, c.z} : Set L) ⊆ {c.φ, c.z, (c.val c.h)⁻¹} :=
    Set.insert_subset_insert (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
  have ht : ({c.φ, c.z, (c.val c.h)⁻¹} : Set L) ⊆ insert (c.val c.h)⁻¹ {c.φ, c.z} := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto
  have hinv : (c.val c.h)⁻¹ ∈ ({c.φ, c.z, (c.val c.h)⁻¹} : Set L) := by simp
  refine ⟨v456779 c hc.tr hc.monic hc.degree hc.root hc.top,
    w611967 c hc.tr hc.monic hc.degree hc.root hc.top, fun y => ⟨fun hy => ?_, ?_⟩,
    fun y => w985743 hst (w510790 c hh) hc.ne hinv ht y, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := w629478 c hy
    obtain ⟨r, hr, hd, e⟩ := reduce c hc.monic hc.root hG hp
    exact ⟨r, hd, w468405.1 hr, e⟩
  · rintro ⟨p, -, hp, rfl⟩
    exact w510790 c (w468405.2 hp)
  · intro R' _ _ hR
    apply w035533 R R' hR
    have hA : w310676 R R' hR {c.φ, c.z} := w517243 R R' hR _ (mono c) (fun p => w471959 c p)
      (fun y hy => w209627 c hc.monic hc.root hG n0 hy) (w111708 c hc.tr hc.monic hc.degree hc.root hc.top)
    exact w638258 R R' hR (w095858 le_rfl hst) hA (w510790 c hh) hc.ne (w551681 hinv)
      (fun y hy => (w985743 hst (w510790 c hh) hc.ne hinv ht y).1 hy)

end w439130.v240138
